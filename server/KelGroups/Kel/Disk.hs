{-# LANGUAGE NamedFieldPuns #-}

{- |
Module      : KelGroups.Kel.Disk
Description : What the groups have come to, beside their histories
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

The server keeps every event of every history in @member_kel_events@. Beside
them it keeps what they come to, so that it need not read them again to take
the next action or to answer who has read the earlier ones:

  * @group_now@, a row for each group: its last action, how many it has had,
    the group as that one left it, for whom its key was last made, and the
    state of the application;
  * @identity_now@, a row for each identity: the group it is for, the place of
    the action by which it first was in it (none for who never was), how many
    events its history has and the last of them, and where it stood at its last
    action;
  * @group_line@, a row for each action: its place in the group, whose event it
    is, and whether it changes the group's key.

All of it follows from the histories ('derive'), and is changed in the
transaction that stores an event. A file without it, or where it is not of
these histories, as one that an earlier version wrote to, gets it made again
('rebuild').
-}
module KelGroups.Kel.Disk
    ( -- * What is kept
      Written (..)
    , Here (..)
    , createTables
    , agrees
    , rebuild
    , differs

      -- * One group
    , readHere
    , readWhole
    , writeWhole
    , resting
    , writeAction
    , writeMember
    , forgetMember
    , homeOf
    , homes

      -- * Histories
    , Range (..)
    , insertEvent
    , readEvent
    , readMember
    , readRange
    , actionAt
    , newsAfter
    , pieceAfter
    , keyChanges
    ) where

import Control.Exception (evaluate)
import Control.Monad (forM, forM_, unless)
import Data.Aeson
    ( Value
    , eitherDecodeStrict
    , toJSON
    )
import Data.Aeson.Encoding (encodingToLazyByteString)
import Data.Aeson.Types (parseEither)
import Data.Bifunctor (first)
import Data.ByteString.Lazy qualified as LBS
import Data.Either (fromLeft, isRight, partitionEithers)
import Data.Foldable (toList)
import Data.Function (on)
import Data.List (groupBy, sort, sortOn)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes, isJust, listToMaybe, mapMaybe)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Database.SQLite.Simple
    ( Connection
    , Only (..)
    , execute
    , executeMany
    , execute_
    , query
    , query_
    )
import KelGroups.Address (Address, address)
import KelGroups.App (AppRules)
import KelGroups.Checkpoint
    ( Checkpoint (..)
    , canonicalJson
    , decodeCheckpoint
    , encodeGroup
    , encodePerson
    , fits
    , parseGroup
    , parsePerson
    )
import KelGroups.Group
    ( Action (..)
    , Chain
    , Hosted (..)
    , KeyCopy (..)
    , Locking (keyChange)
    , chainActions
    , chainCheckpoint
    , chainCount
    , chainGroup
    , chainLocked
    , decodeAction
    , head
    , peopleOf
    , rebuildChains
    , restingChain
    )
import KelGroups.Kel
    ( KelRefusal (..)
    , MemberKel
    , Standing (..)
    , fromStanding
    , host
    , kelEvents
    , kelHome
    , kelPrefix
    , newerKindReason
    , replayKel
    , replayOn
    , standing
    )
import KelGroups.Kel qualified as Kel
import KelGroups.Kel.Codec
    ( decodeEvent
    , decodeSignatures
    , encodeSignatures
    )
import KelGroups.Pieces (KeyTold (..), toldBy)
import KelGroups.Replay (replayChain)
import Keri.Event
    ( Event (..)
    , eventDigest
    , eventPrefix
    , eventSequenceNumber
    )
import Keri.Event.Serialize (serializeEvent)
import Keri.Kel (SignedEvent (..))
import Prelude hiding (head)

-- | How the state of the application is written.
data Written s = Written
    { written :: s -> Value
    , unwritten :: Value -> Either String s
    }

{- | What the server needs of one group to take an action and to answer for it,
without its histories: the identities that are for it, where each stands, and
the group as its last action left it ('resting').
-}
data Here s = Here
    { hereHosted :: Hosted
    , hereApp :: Maybe s
    -- ^ None where there is no group
    , herePoint :: Maybe (Text, Int)
    -- ^ The action of the checkpoint held out, and its place
    }

{- | The way all this is written, and the program that made it. Another one makes
a program write it anew when it opens the file.
-}
formatOf :: Text -> Text
formatOf program = "1 " <> program

-- | Create what is not there.
createTables :: Connection -> IO ()
createTables conn =
    mapM_
        (execute_ conn)
        [ "CREATE TABLE IF NOT EXISTS identity_now \
          \( prefix TEXT PRIMARY KEY \
          \, home TEXT NOT NULL \
          \, joined INTEGER \
          \, events INTEGER NOT NULL \
          \, tip TEXT NOT NULL \
          \, acted INTEGER NOT NULL \
          \, standing TEXT \
          \)"
        , "CREATE INDEX IF NOT EXISTS identity_home ON identity_now (home)"
        , "CREATE TABLE IF NOT EXISTS group_now \
          \( group_id TEXT PRIMARY KEY \
          \, head TEXT NOT NULL \
          \, count INTEGER NOT NULL \
          \, state TEXT NOT NULL \
          \, made_for TEXT \
          \, app TEXT NOT NULL \
          \)"
        , "CREATE TABLE IF NOT EXISTS group_line \
          \( group_id TEXT NOT NULL \
          \, n INTEGER NOT NULL \
          \, prefix TEXT NOT NULL \
          \, sn INTEGER NOT NULL \
          \, keyed INTEGER NOT NULL \
          \, PRIMARY KEY (group_id, n) \
          \) WITHOUT ROWID"
        , "CREATE UNIQUE INDEX IF NOT EXISTS line_of \
          \ON group_line (prefix, sn, n)"
        , "CREATE TABLE IF NOT EXISTS now_format \
          \( one INTEGER PRIMARY KEY CHECK (one = 1) \
          \, format TEXT NOT NULL \
          \)"
        ]

{- | Whether this program kept it, as here, and it is of these histories: of each
identity that there is, as many events and the same last one.
-}
agrees :: Connection -> Text -> IO Bool
agrees conn program = do
    how <- query_ conn "SELECT format FROM now_format"
    others <-
        query_
            conn
            "SELECT count(*) FROM \
            \( SELECT prefix, count(*) AS events, max(sn) AS last \
            \  FROM member_kel_events GROUP BY prefix ) AS h \
            \LEFT JOIN identity_now AS i ON i.prefix = h.prefix \
            \WHERE i.prefix IS NULL OR i.events <> h.events OR i.tip <> \
            \( SELECT digest FROM member_kel_events AS e \
            \  WHERE e.prefix = h.prefix AND e.sn = h.last )"
    gone <-
        query_
            conn
            "SELECT count(*) FROM identity_now AS i WHERE NOT EXISTS \
            \( SELECT 1 FROM member_kel_events AS e WHERE e.prefix = i.prefix )"
    pure $
        map fromOnly how == [formatOf program]
            && map fromOnly others == [0 :: Int]
            && map fromOnly gone == [0 :: Int]

-- --------------------------------------------------------
-- What follows from the histories
-- --------------------------------------------------------

-- | prefix, home, joined, events, tip, last action's number, standing
type IdentityRow = (Text, Text, Maybe Int, Int, Text, Int, Maybe Text)

-- | group, place, prefix, sn, whether it changes the key
type LineRow = (Text, Int, Text, Int, Bool)

-- | group, head, count, state, made for, application
type NowRow = (Text, Text, Int, Text, Maybe Text, Text)

-- | All that is kept of the identities for one group, and of that group.
type Derived = ([IdentityRow], [LineRow], [NowRow])

-- | What is kept of one group, from its whole history.
derive :: Written s -> Text -> Hosted -> Maybe s -> Derived
derive codec g Hosted{hostedKels, hostedChains} app =
    ( map row (Map.elems ofGroup)
    , line
    , maybe [] pure (nowRow codec g <$> chain <*> app)
    )
  where
    ofGroup = Map.filter ((== g) . kelHome) hostedKels
    chain = Map.lookup g hostedChains
    numbered = zip [1 ..] (maybe [] chainActions chain)
    line = [lineRow g n a | (n, a) <- numbered]
    firsts =
        Map.fromListWith
            min
            [(x, n) | (n, a) <- numbered, x <- toList (peopleOf [a])]
    row kel = identityRow (Map.lookup (kelPrefix kel) firsts) kel

lineRow :: Text -> Int -> Action -> LineRow
lineRow g n a =
    ( g
    , n
    , signer a
    , eventSequenceNumber (event (signed a))
    , isJust (keyChange (locking a))
    )

nowRow :: Written s -> Text -> Chain -> s -> NowRow
nowRow codec g chain app =
    ( g
    , head chain
    , chainCount chain
    , textOf (encodeGroup (chainGroup chain))
    , textOf . toJSON <$> chainLocked chain
    , textOf (written codec app)
    )

identityRow :: Maybe Int -> MemberKel -> IdentityRow
identityRow joined kel =
    ( kelPrefix kel
    , kelHome kel
    , joined
    , Kel.lastSn kel + 1
    , Kel.tip kel
    , maybe (-1) standingSn stood
    , textOf . encodePerson <$> stood
    )
  where
    stood = if acted kel then standing kel else Nothing

-- | Whether an identity has signed an action.
acted :: MemberKel -> Bool
acted kel =
    isJust (Kel.standsFrom kel)
        || or [True | SignedEvent{event = Interaction{}} <- kelEvents kel]

textOf :: Value -> Text
textOf = TE.decodeUtf8 . canonicalJson

valueOf :: Text -> Either String Value
valueOf = eitherDecodeStrict . TE.encodeUtf8

putIdentity :: Connection -> IdentityRow -> IO ()
putIdentity conn =
    execute
        conn
        "INSERT OR REPLACE INTO identity_now \
        \(prefix, home, joined, events, tip, acted, standing) \
        \VALUES (?, ?, ?, ?, ?, ?, ?)"

putLine :: Connection -> [LineRow] -> IO ()
putLine conn =
    executeMany
        conn
        "INSERT INTO group_line (group_id, n, prefix, sn, keyed) \
        \VALUES (?, ?, ?, ?, ?)"

putNow :: Connection -> NowRow -> IO ()
putNow conn =
    execute
        conn
        "INSERT OR REPLACE INTO group_now \
        \(group_id, head, count, state, made_for, app) \
        \VALUES (?, ?, ?, ?, ?, ?)"

-- | Keep this of a group and its identities, and nothing that was before.
writeWhole
    :: Connection -> Written s -> Text -> Hosted -> Maybe s -> IO ()
writeWhole conn codec g hosted app = do
    execute conn "DELETE FROM identity_now WHERE home = ?" (Only g)
    execute conn "DELETE FROM group_line WHERE group_id = ?" (Only g)
    execute conn "DELETE FROM group_now WHERE group_id = ?" (Only g)
    let (people, line, now) = derive codec g hosted app
    forM_ people (putIdentity conn)
    putLine conn line
    forM_ now (putNow conn)

{- | Make all of it again from the histories, a group at a time, each judged as
if it came now. The first fault, if there is any: a history that is only newer
does not hide a fault in another one, and histories are judged before chains.
Called in a transaction, which a fault must undo.
-}
rebuild
    :: Connection
    -> Text
    -> AppRules s
    -> Written s
    -> IO (Either String ())
rebuild conn program rules codec = do
    forM_
        ["identity_now", "group_line", "group_now", "now_format"]
        (\t -> execute_ conn ("DELETE FROM " <> t))
    people <- query_ conn "SELECT DISTINCT prefix FROM member_kel_events"
    homed <- forM people $ \(Only pfx) -> do
        begun <- readEvents conn pfx (-1) 0
        let named = either (const T.empty) kelHome $ do
                se <- maybe (Left "") (first (const "") . fromRow) (listToMaybe begun)
                first show (host se)
        home <- evaluate named
        pure (home, [pfx])
    faults <- forM (Map.toList (Map.fromListWith (<>) homed)) $ \(g, pfxs) -> do
        rows <-
            concat <$> forM (sort pfxs) (\p -> readEvents conn p (-1) maxBound)
        points <- readPoint conn g
        case judge g rows of
            Left fault -> do
                -- what is wrong may be told better by whom the others are for
                begun <- forM people $ \(Only p) ->
                    if p `elem` pfxs then pure [] else readEvents conn p (-1) 0
                pure . Just $ fromLeft fault (judge g (rows <> concat begun))
            Right (hosted, app) -> do
                writeWhole conn codec g hosted app
                -- one that is not of this history any more is no loss: the
                -- history is here, and the admins can make another
                forM_ points $ \c ->
                    unless
                        ( maybe
                            False
                            (\ch -> isRight (fits (hostedKels hosted) ch c))
                            (Map.lookup g (hostedChains hosted))
                        )
                        $ execute
                            conn
                            "DELETE FROM group_checkpoint WHERE group_id = ?"
                            (Only g)
                pure Nothing
    execute
        conn
        "INSERT INTO now_format (one, format) VALUES (1, ?)"
        (Only (formatOf program))
    pure $
        maybe
            (Right ())
            (Left . snd)
            (listToMaybe (sortOn fst (catMaybes faults)))
  where
    judge g rows = do
        kels <- first (\(r, p, why) -> ((r, p), why)) (loadKels rows)
        chains <- first ((2 :: Int, g),) (rebuildChains kels)
        app <-
            first ((3, g),) $
                traverse (application rules) (Map.lookup g chains)
        pure (only kels chains, app)
    only kels chains =
        Hosted
            { hostedKels = kels
            , hostedChains = chains
            , hostedSince = Map.empty
            , hostedWaits = Map.empty
            , hostedLeft = Set.empty
            }

application :: AppRules s -> Chain -> Either String s
application rules chain =
    first refused $ snd <$> replayChain rules chain
  where
    refused (d, r) =
        T.unpack d <> ": the application refuses it, " <> show r

{- | The groups, by their identifiers, of which something else is kept than what
follows from their histories. None, whatever happened to the file by this
program.
-}
differs :: Connection -> AppRules s -> Written s -> IO [Text]
differs conn rules codec = do
    all' <- homes conn
    fmap catMaybes . forM all' $ \g -> do
        whole <- readWhole conn g
        people <-
            query
                conn
                "SELECT prefix, home, joined, events, tip, acted, standing \
                \FROM identity_now WHERE home = ? ORDER BY prefix"
                (Only g)
        line <-
            query
                conn
                "SELECT group_id, n, prefix, sn, keyed FROM group_line \
                \WHERE group_id = ? ORDER BY n"
                (Only g)
        now <-
            query
                conn
                "SELECT group_id, head, count, state, made_for, app \
                \FROM group_now WHERE group_id = ?"
                (Only g)
        let same = do
                hosted <- whole
                app <-
                    traverse (application rules) (Map.lookup g (hostedChains hosted))
                pure (derive codec g hosted app == (people, line, now))
        pure (if same == Right True then Nothing else Just g)

-- | Every group an identity that is here is for, whether it is here or not.
homes :: Connection -> IO [Text]
homes conn =
    map fromOnly
        <$> query_ conn "SELECT DISTINCT home FROM identity_now ORDER BY home"

-- | The group that an identity that is here is for.
homeOf :: Connection -> Text -> IO (Maybe Text)
homeOf conn pfx =
    fmap fromOnly . listToMaybe
        <$> query conn "SELECT home FROM identity_now WHERE prefix = ?" (Only pfx)

-- --------------------------------------------------------
-- One group
-- --------------------------------------------------------

-- | What is kept of the group with this identifier, and who is for it.
readHere :: Connection -> Written s -> Text -> IO (Here s)
readHere conn codec g = do
    people <-
        query
            conn
            "SELECT prefix, joined, standing FROM identity_now \
            \WHERE home = ? ORDER BY prefix"
            (Only g)
    after <-
        query
            conn
            "SELECT e.prefix, e.sn, e.event_bytes, e.signatures, e.digest \
            \FROM identity_now AS i JOIN member_kel_events AS e \
            \ON e.prefix = i.prefix AND e.sn > i.acted \
            \WHERE i.home = ? ORDER BY e.prefix, e.sn"
            (Only g)
    now <-
        query
            conn
            "SELECT head, count, state, made_for, app FROM group_now \
            \WHERE group_id = ?"
            (Only g)
    (since, waits, left) <- readPlaces conn g
    point <- readPoint conn g
    orFail $ do
        events <-
            Map.fromListWith (flip (<>))
                <$> traverse
                    (\r@(p, _, _, _, _) -> (p,) . pure <$> fromRow r)
                    after
        kels <-
            forM people $ \(pfx, joined, stood) -> do
                let more = Map.findWithDefault [] pfx events
                kel <- case stood of
                    Just s -> do
                        at <- valueOf s >>= parseEither (parsePerson g)
                        first show (fromStanding at >>= (`replayOn` more))
                    Nothing -> case more of
                        e : es -> first show (replayKel e es)
                        [] -> Left (T.unpack pfx <> ": no history")
                pure (kel, joined :: Maybe Int)
        chain <- forM (listToMaybe now) $ \(h, n, state, madeFor, app) -> do
            group <- valueOf state >>= parseEither parseGroup
            holders <-
                traverse
                    (eitherDecodeStrict . TE.encodeUtf8)
                    (madeFor :: Maybe Text)
            stand <- traverse stands [kel | (kel, Just _) <- kels]
            s <- valueOf app >>= unwritten codec
            pure (restingChain g h n group holders stand, s)
        pure
            Here
                { hereHosted =
                    Hosted
                        { hostedKels =
                            Map.fromList [(kelPrefix k, k) | (k, _) <- kels]
                        , hostedChains = maybe Map.empty (Map.singleton g . fst) chain
                        , hostedSince = since
                        , hostedWaits = waits
                        , hostedLeft = left
                        }
                , hereApp = snd <$> chain
                , herePoint = (\c -> (pointHead c, pointCount c)) <$> point
                }
  where
    orFail =
        either
            (fail . (("member KEL store: group " <> T.unpack g <> ": ") <>))
            pure

-- | Where an identity stands, which every history that is taken says.
stands :: MemberKel -> Either String Standing
stands kel =
    maybe
        (Left (T.unpack (kelPrefix kel) <> ": where it stands is not known"))
        Right
        (standing kel)

{- | A group and its identities after an action was taken, without what came
before: where who signed it stands now, and the group as it left it.
-}
resting :: Text -> Action -> Hosted -> Either String Hosted
resting g a hosted@Hosted{hostedKels, hostedChains} =
    case Map.lookup g hostedChains of
        Nothing -> pure hosted
        Just chain -> do
            let before = maybe [] pointPeople (chainCheckpoint chain)
                known = Set.fromList (map standingPrefix before)
                new = toList (peopleOf [a] `Set.difference` known)
            people <- traverse stands (mapMaybe (`Map.lookup` hostedKels) new)
            own <- case Map.lookup (signer a) hostedKels of
                Nothing -> pure Map.empty
                Just kel ->
                    stands kel
                        >>= fmap (Map.singleton (signer a)) . first show . fromStanding
            pure
                hosted
                    { hostedKels = Map.union own hostedKels
                    , hostedChains =
                        Map.insert
                            g
                            ( restingChain
                                g
                                (head chain)
                                (chainCount chain)
                                (chainGroup chain)
                                (chainLocked chain)
                                (before <> people)
                            )
                            hostedChains
                    }

{- | Keep what an action led to, beside its event: the group with the action as
its last, and its signer.
-}
writeAction
    :: Connection -> Written s -> Text -> Action -> Hosted -> s -> IO ()
writeAction conn codec g a Hosted{hostedKels, hostedChains} app =
    forM_ (Map.lookup g hostedChains) $ \chain -> do
        let n = chainCount chain
        forM_ (Map.lookup (signer a) hostedKels) $ \kel -> do
            joined <- joinedAt (signer a)
            putIdentity conn (identityRow joined kel)
        forM_ (peopleOf [a]) $ \x ->
            execute
                conn
                "UPDATE identity_now SET joined = ? \
                \WHERE prefix = ? AND joined IS NULL"
                (n, x)
        putLine conn [lineRow g n a]
        putNow conn (nowRow codec g chain app)
  where
    joinedAt x =
        maybe Nothing fromOnly . listToMaybe
            <$> query
                conn
                "SELECT joined FROM identity_now WHERE prefix = ?"
                (Only x)

-- | Keep an identity as its first event or a change of its keys left it.
writeMember :: Connection -> MemberKel -> IO ()
writeMember conn kel =
    execute
        conn
        "INSERT INTO identity_now \
        \(prefix, home, joined, events, tip, acted, standing) \
        \VALUES (?, ?, NULL, ?, ?, -1, NULL) \
        \ON CONFLICT (prefix) DO UPDATE SET \
        \events = excluded.events, tip = excluded.tip"
        (kelPrefix kel, kelHome kel, Kel.lastSn kel + 1, Kel.tip kel)

-- | Forget what is kept of an identity.
forgetMember :: Connection -> Text -> IO ()
forgetMember conn =
    execute conn "DELETE FROM identity_now WHERE prefix = ?" . Only

{- | A group and who is for it with their whole histories, each event judged
again. It takes as long as the history is.
-}
readWhole :: Connection -> Text -> IO (Either String Hosted)
readWhole conn g = do
    rows <-
        query
            conn
            "SELECT e.prefix, e.sn, e.event_bytes, e.signatures, e.digest \
            \FROM identity_now AS i JOIN member_kel_events AS e \
            \ON e.prefix = i.prefix \
            \WHERE i.home = ? ORDER BY e.prefix, e.sn"
            (Only g)
    (since, waits, left) <- readPlaces conn g
    pure $ do
        kels <- first (\(_, _, why) -> why) (loadKels rows)
        chains <- rebuildChains kels
        pure
            Hosted
                { hostedKels = kels
                , hostedChains = chains
                , hostedSince = since
                , hostedWaits = waits
                , hostedLeft = left
                }

-- | Where a group came from, where it is waited for, and if it had left.
readPlaces
    :: Connection
    -> Text
    -> IO (Map Text Address, Map Text Address, Set.Set Text)
readPlaces conn g = do
    since <-
        query
            conn
            "SELECT address FROM group_since WHERE group_id = ?"
            (Only g)
    waits <-
        query
            conn
            "SELECT address, had_left FROM group_waits WHERE group_id = ?"
            (Only g)
    (,,)
        <$> at [a | Only a <- since]
        <*> at (map fst waits)
        <*> pure (Set.fromList [g | (_, True) <- waits])
  where
    at =
        either
            (fail . (T.unpack g <>) . (": " <>) . T.unpack)
            (pure . Map.fromList . map (g,))
            . traverse address

-- | The checkpoint held out of a group, if it can be read.
readPoint :: Connection -> Text -> IO (Maybe Checkpoint)
readPoint conn g = do
    found <-
        query
            conn
            "SELECT checkpoint FROM group_checkpoint WHERE group_id = ?"
            (Only g)
    pure $
        listToMaybe
            [ c
            | Only bytes <- found
            , Right c <- [valueOf bytes >>= decodeCheckpoint]
            ]

-- --------------------------------------------------------
-- Histories
-- --------------------------------------------------------

-- | A stored event row: prefix, sn, event bytes, signatures, digest.
type Row = (Text, Int, Text, Text, Text)

{- | Some events of one history: those after one number, up to another which is
the last of them.
-}
data Range = Range
    { rangeOf :: Text
    , rangeAfter :: Int
    , rangeUpTo :: Int
    }
    deriving stock (Show, Eq)

insertEvent :: Connection -> SignedEvent -> IO ()
insertEvent conn =
    execute
        conn
        "INSERT INTO member_kel_events \
        \(prefix, sn, event_bytes, signatures, digest) \
        \VALUES (?, ?, ?, ?, ?)"
        . toRow

readEvents :: Connection -> Text -> Int -> Int -> IO [Row]
readEvents conn pfx after upTo =
    query
        conn
        "SELECT prefix, sn, event_bytes, signatures, digest \
        \FROM member_kel_events WHERE prefix = ? AND sn > ? AND sn <= ? \
        \ORDER BY sn"
        (pfx, after, upTo)

-- | The event with this number in a history.
readEvent :: Connection -> Text -> Int -> IO (Maybe SignedEvent)
readEvent conn pfx sn = do
    rows <- readEvents conn pfx (sn - 1) sn
    traverse (either fail pure . fromRow) (listToMaybe rows)

-- | The whole history of an identity, judged again.
readMember :: Connection -> Text -> IO (Maybe MemberKel)
readMember conn pfx = do
    rows <- readEvents conn pfx (-1) maxBound
    either
        (\(_, _, why) -> fail why)
        (pure . Map.lookup pfx)
        (loadKels rows)

{- | The first of these events, no more than this many: the number of each, how
it is written and its signatures.
-}
readRange :: Connection -> Int -> Range -> IO [(Int, Text, Text)]
readRange conn most Range{rangeOf, rangeAfter, rangeUpTo} =
    query
        conn
        "SELECT sn, event_bytes, signatures FROM member_kel_events \
        \WHERE prefix = ? AND sn > ? AND sn <= ? ORDER BY sn LIMIT ?"
        (rangeOf, rangeAfter, rangeUpTo, most)

{- | What there is of these histories, each up to its last event, for who has of
each the events up to these numbers.
-}
newsAfter :: Map Text Integer -> [MemberKel] -> [Range]
newsAfter have kels =
    [ Range (kelPrefix kel) after upTo
    | kel <- kels
    , let upTo = Kel.lastSn kel
          after = hasUpTo have (kelPrefix kel)
    , after < upTo
    ]

hasUpTo :: Map Text Integer -> Text -> Int
hasUpTo have pfx =
    maybe
        (-1)
        (fromInteger . min (toInteger (maxBound :: Int)))
        (Map.lookup pfx have)

-- | The action at this place of a group, by its digest.
actionAt :: Connection -> Text -> Int -> IO (Maybe Text)
actionAt conn g n =
    fmap fromOnly . listToMaybe
        <$> query
            conn
            "SELECT e.digest FROM group_line AS l \
            \JOIN member_kel_events AS e \
            \ON e.prefix = l.prefix AND e.sn = l.sn \
            \WHERE l.group_id = ? AND l.n = ?"
            (g, n)

{- | 'KelGroups.Pieces.pieceOf' from the disk: the next actions of a group of
which this many are counted, no more than asked for, and what comes with them;
nothing when no more than that are left.
-}
pieceAfter
    :: Connection
    -> Text
    -> Int
    -> [MemberKel]
    -- ^ Everybody who ever was in it
    -> Map Text Integer
    -> Int
    -> IO (Maybe (Text, [Range]))
pieceAfter conn g count kels have most = do
    nexts <- forM kels $ \kel ->
        query
            conn
            "SELECT n FROM group_line WHERE prefix = ? AND sn > ? AND n <= ? \
            \ORDER BY sn LIMIT 1"
            (kelPrefix kel, hasUpTo have (kelPrefix kel), count)
    let next = minimum (maxBound : map fromOnly (concat nexts))
        end = next + most - 1
    if next > count || most > count || end >= count
        then pure Nothing
        else do
            lastOne <- actionAt conn g end
            ranges <- forM kels $ \kel -> do
                let pfx = kelPrefix kel
                    after = hasUpTo have pfx
                joined <-
                    query
                        conn
                        "SELECT joined FROM identity_now WHERE prefix = ?"
                        (Only pfx)
                -- the first that is in no piece yet, past what they have: they
                -- may have one of their own that comes after this piece
                ahead <-
                    query
                        conn
                        "SELECT sn FROM group_line \
                        \WHERE prefix = ? AND sn > ? AND n > ? AND n <= ? \
                        \ORDER BY sn LIMIT 1"
                        (pfx, after, end, count)
                let there = any (<= end) (listToMaybe joined >>= fromOnly)
                    upTo = maybe (Kel.lastSn kel) (subtract 1 . fromOnly) (listToMaybe ahead)
                pure [Range pfx after upTo | there, after < upTo]
            pure $ (,concat ranges) <$> lastOne

{- | 'KelGroups.Pieces.keysTold' from the disk: every change of key among the
first actions of a group, this many, as it is told to this member.
-}
keyChanges :: Connection -> Text -> Int -> Text -> IO [KeyTold]
keyChanges conn g count who = do
    places <-
        query
            conn
            "SELECT prefix, sn FROM group_line \
            \WHERE group_id = ? AND keyed = 1 AND n <= ? ORDER BY n"
            (g, count)
    fmap catMaybes . forM places $ \(pfx, sn) -> do
        found <- readEvent conn pfx sn
        let told = do
                a <- found >>= either (const Nothing) Just . decodeAction
                k <- toldBy a
                pure k{toldCopies = filter ((== who) . copyMember) (toldCopies k)}
        -- the copies of the others go now, and not when it is sent
        forM_ told (evaluate . length . toldCopies)
        pure told

toRow :: SignedEvent -> Row
toRow SignedEvent{event, signatures} =
    ( eventPrefix event
    , eventSequenceNumber event
    , TE.decodeUtf8 (serializeEvent event)
    , TE.decodeUtf8
        . LBS.toStrict
        . encodingToLazyByteString
        $ encodeSignatures signatures
    , eventDigest event
    )

{- | Rebuild stored KELs through the rule. The first fault: how grave, 0 for
one and 1 for a history that is only newer, in which history, and what it is.
-}
loadKels :: [Row] -> Either (Int, Text, String) (Map Text MemberKel)
loadKels rows =
    case partitionEithers (map one (groupBy ((==) `on` rowPrefix) rows)) of
        (unread, kels) -> case sortOn (\(r, p, _) -> (r, p)) unread of
            fault : _ -> Left fault
            [] -> Right (Map.fromList kels)
  where
    rowPrefix (p, _, _, _, _) = p
    one these =
        let pfx = maybe T.empty rowPrefix (listToMaybe these)
        in  first
                (\(newer, why) -> (if newer then 1 else 0, pfx, why))
                (loadKel these)

-- | A history, or whether it is only newer and why it was not read.
loadKel :: [Row] -> Either (Bool, String) (Text, MemberKel)
loadKel rows = do
    ses <- traverse (first (False,) . fromRow) rows
    case ses of
        [] -> Left (False, "empty KEL")
        e : es -> do
            kel <- either (Left . refused) Right (replayKel e es)
            pure (kelPrefix kel, kel)
  where
    refused r = (r == NewerKind, "KEL " <> T.unpack pfx <> ": " <> why r)
    why = \case
        NewerKind -> T.unpack newerKindReason
        r -> show r
    pfx = case rows of
        (p, _, _, _, _) : _ -> p
        [] -> T.empty

-- | Decode a row; its columns must be those of the event it holds.
fromRow :: Row -> Either String SignedEvent
fromRow (pfx, sn, bytes, sigs, dg) = do
    let raw = TE.encodeUtf8 bytes
    evt <- eitherDecodeStrict raw >>= decodeEvent
    unless (serializeEvent evt == raw) $
        Left (at "event bytes are not canonical")
    unless
        ( eventPrefix evt == pfx
            && eventSequenceNumber evt == sn
            && eventDigest evt == dg
        )
        $ Left (at "row columns disagree with the event")
    ss <- eitherDecodeStrict (TE.encodeUtf8 sigs) >>= decodeSignatures
    pure SignedEvent{event = evt, signatures = ss}
  where
    at msg = T.unpack pfx <> " sn " <> show sn <> ": " <> msg
