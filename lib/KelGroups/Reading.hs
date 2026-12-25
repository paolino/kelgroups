{-# LANGUAGE RecordWildCards #-}

{- |
Module      : KelGroups.Reading
Description : What members' programs make of a group whose content is locked
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

The server of a group that has a key sees who signed, when, and what the
group rules need; the rest is locked, and every member's program judges it by
itself (Lean @Reading@). An action that breaks the application's rules, or
whose signer saw another state, stays in the history and counts for nothing,
for everybody alike. The program that has not the version of the rules in
force stops and says so.
-}
module KelGroups.Reading
    ( -- * An application
      Program (..)

      -- * Reading
    , Reader (..)
    , Reading (..)
    , Held (..)
    , Shown (..)
    , Why (..)
    , Stopped (..)
    , readChain
    , readAt
    , nothingInClear

      -- * Writing
    , Fresh (..)
    , write
    , found
    , Unwritten (..)
    ) where

import Control.Monad (foldM, guard)
import Data.Aeson
    ( Value
    , decodeStrict
    , encode
    , object
    , withObject
    , (.:)
    , (.=)
    )
import Data.Aeson.Types (parseMaybe)
import Data.Bifunctor (first)
import Data.ByteArray.Encoding
    ( Base (Base64URLUnpadded)
    , convertFromBase
    , convertToBase
    )
import Data.ByteString (ByteString)
import Data.ByteString.Lazy qualified as LB
import Data.Foldable (find)
import Data.List qualified as List
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isNothing, listToMaybe)
import Data.Text (Text)
import Data.Text.Encoding qualified as TE
import KelGroups.App (AppRefusal (..), AppRules (..), Happening)
import KelGroups.Group
    ( Action (..)
    , Chain
    , Config (rulesVersion)
    , Group (config, groupRoster)
    , Holder
    , KeyBack (..)
    , KeyChange (..)
    , KeyCopy (..)
    , Locking (..)
    , Move (..)
    , Payload (Add, App)
    , Roster (..)
    , Stepped (..)
    , actionDigest
    , advance
    , chainActions
    , chainId
    , chainLocked
    , clockSkew
    , emptyGroup
    , head
    , holdersOf
    , moveOf
    , noLocking
    , step
    )
import KelGroups.Kel (MemberKel)
import KelGroups.Kel.Codec (exactKeys)
import KelGroups.Locked
import Keri.Cesr.Decode qualified as Cesr
import Keri.Cesr.Primitive (Primitive (raw))
import Numeric.Natural (Natural)
import Prelude hiding (head)

{- | An application as the members run it (Lean @Program@): the versions of
its rules that the program has, and a fingerprint of the state.
-}
data Program s = Program
    { start :: s
    , version :: Natural -> Maybe (AppRules s)
    , print' :: s -> Text
    }

-- | Who reads, and the seed of each key they have signed with.
data Reader = Reader
    { readerId :: Text
    , readerSeeds :: Map Text ByteString
    -- ^ By public key
    }

-- | Lean @Held@: a key, and the action that brought it.
data Held = Held {heldAt :: Text, heldKey :: GroupKey}
    deriving stock (Eq)

-- | What a program shows of an action.
data Shown
    = -- | It has nothing for the application
      Plain
    | Counted
    | -- | Recorded, and not counted
      NotValid Why
    deriving stock (Eq, Show)

data Why
    = -- | It does not open with the key in force, or is not as it should be
      NotReadable
    | -- | Its signer saw another state
      SawOther
    | RulesRefused AppRefusal
    deriving stock (Eq, Show)

-- | A group as a member reads it.
data Reading s = Reading
    { readGroup :: Group
    , readState :: s
    , readKeys :: [Held]
    -- ^ Newest first
    , readShown :: [(Action, Maybe Value, Shown)]
    -- ^ Oldest first, with what the application was given
    , lastGood :: Bool
    -- ^ Whether the last change of key was right
    }

-- | Why a program cannot say what the state is.
data Stopped
    = -- | The rules in force since this action are of a version it has not
      TooOld Natural Text
    | {- | No key for this reader yet: the one who let them in made a wrong
      copy, and the next action of anybody else brings a right one
      -}
      NoKeyYet
    | -- | The application refuses an action everybody can read
      Broken Text AppRefusal
    deriving stock (Eq, Show)

-- | What is locked in an action.
data Body = Body
    { seen :: Text
    -- ^ The fingerprint of the state before the action
    , what :: Maybe Value
    }
    deriving stock (Eq, Show)

-- ----------------------------------------------------------
-- Keys
-- ----------------------------------------------------------

text64 :: ByteString -> Text
text64 = TE.decodeUtf8 . convertToBase Base64URLUnpadded

bytes64 :: Text -> Maybe ByteString
bytes64 =
    either (const Nothing) Just
        . convertFromBase Base64URLUnpadded
        . TE.encodeUtf8

-- | The bytes of a public key as KERI writes it.
rawKey :: Text -> Maybe ByteString
rawKey = either (const Nothing) (Just . raw) . Cesr.decode

placeOf :: Action -> Place
placeOf a = Place (gid a) (fromMaybe "" (prev a))

-- | Lean @Change.make@: what an honest member writes for a new key.
make :: Place -> Maybe Held -> [Holder] -> GroupKey -> Maybe KeyChange
make place before holders k = do
    signing <- traverse (rawKey . snd) holders
    pure
        KeyChange
            { keyPrint = text64 (fingerprint place k)
            , keyCopies = zipWith copy holders (copiesFor place k signing)
            , keyBack = back <$> before
            }
  where
    copy (who, key) = KeyCopy who key . text64
    back Held{heldAt, heldKey} =
        KeyBack heldAt (text64 (lockBefore place k heldKey))

-- | The key in the reader's copy, whatever the rest of the change is.
mine :: Reader -> KeyChange -> Maybe GroupKey
mine Reader{readerId, readerSeeds} KeyChange{keyCopies} = do
    KeyCopy{copyWith, copyLocked} <-
        find ((== readerId) . copyMember) keyCopies
    seed <- Map.lookup copyWith readerSeeds
    bytes64 copyLocked >>= openCopy seed

-- | Lean @brings@: the change is what the recipe makes of this key.
brings :: Action -> Maybe Held -> KeyChange -> GroupKey -> Bool
brings a before c k =
    make (placeOf a) before holders k == Just c
  where
    holders = [(copyMember x, copyWith x) | x <- keyCopies c]

{- | The keys before the change with this one, found by going back from key
to key; none when what is found is not what the recipe makes.
-}
earlier
    :: Map Text Action -> Action -> KeyChange -> GroupKey -> Maybe [Held]
earlier actions a c k = case keyBack c of
    Nothing -> [] <$ guard (brings a Nothing c k)
    Just KeyBack{backAt, backLocked} -> do
        a' <- Map.lookup backAt actions
        c' <- keyChange (locking a')
        k' <- bytes64 backLocked >>= openBefore (placeOf a) k
        let held = Held backAt k'
        guard (brings a (Just held) c k)
        (held :) <$> earlier actions' a' c' k'
  where
    -- Every step goes back in the history, or the walk would not end
    actions' = Map.delete (actionDigest a) actions

{- | The keys in force after each action, newest first, and whether the last
change was right (Lean @trail@). The reader goes on from the first change they
can read since they last came in.
-}
trail :: Reader -> Chain -> [([Held], Bool)]
trail me chain = drop 1 (List.scanl next ([], False) actions)
  where
    actions = chainActions chain
    byDigest upTo = Map.fromList [(actionDigest a, a) | a <- upTo]
    next (held, good) a = case keyChange (locking a) of
        Nothing -> (held, good)
        Just c
            | not (toMe c) -> ([], False)
            | otherwise -> case mine me c of
                Nothing -> (held, False)
                Just k
                    | null held ->
                        maybe
                            ([], False)
                            (\older -> (Held (actionDigest a) k : older, True))
                            (earlier (byDigest (before a)) a c k)
                    | brings a (listToMaybe held) c k ->
                        (Held (actionDigest a) k : held, True)
                    | otherwise -> (held, False)
    toMe c = any ((== readerId me) . copyMember) (keyCopies c)
    before a = takeWhile ((/= actionDigest a) . actionDigest) actions

-- ----------------------------------------------------------
-- Reading
-- ----------------------------------------------------------

-- | The group and the state of a chain, as this member reads them.
readChain
    :: Program s -> Reader -> Chain -> Either Stopped (Reading s)
readChain program me chain = do
    keys <- maybe (Left NoKeyYet) Right (allKeys now)
    (group, state, shown) <-
        foldM (one keys) (emptyGroup, start program, []) actions
    pure
        Reading
            { readGroup = group
            , readState = state
            , readKeys = now
            , readShown = reverse shown
            , lastGood = good
            }
  where
    actions = chainActions chain
    (now, good) = case reverse (trail me chain) of
        t : _ -> t
        [] -> ([], False)
    allKeys held
        | isNothing (chainLocked chain) = Just Map.empty
        | null held = Nothing
        | otherwise = Just (inForce held)
    -- The key in force at each action that brought one or came after
    inForce held =
        Map.fromList . drop 1 $
            List.scanl
                ( \(_, k) a ->
                    let d = actionDigest a
                        k' = maybe k (Just . heldKey) (find ((== d) . heldAt) held)
                    in  (d, k')
                )
                ("", Nothing)
                actions
    rulesOf at n =
        maybe (Left (TooOld n at)) Right (version program n)
    one keys (g, s, shown) a = do
        let m = moveOf a
            stepped = step clockSkew g m
            digest = actionDigest a
        rules <- rulesOf digest (stepRules stepped)
        let s1 = told rules (passed stepped) s
            judged = appJudge rules (stepThreshold stepped) (stepView stepped) (mover m)
        (s2, given, sign) <- case (chainLocked chain, content (locking a)) of
            (Nothing, _) -> case applied m of
                Nothing -> pure (s1, Nothing, Plain)
                Just d ->
                    either
                        (Left . Broken digest)
                        (\s' -> pure (s', Just d, Counted))
                        (judged d s1)
            (Just _, Nothing) -> pure (s1, Nothing, Plain)
            (Just _, Just box) ->
                pure $
                    either
                        (\(given, why) -> (s1, given, NotValid why))
                        id
                        (inside digest judged s1 box)
        pure
            ( stepGroup stepped
            , told rules (caused stepped) s2
            , (a, given, sign) : shown
            )
      where
        inside digest judged s1 box = do
            k <-
                maybe (Left (Nothing, NotReadable)) Right $
                    Map.findWithDefault Nothing digest keys
            Body{seen, what} <-
                maybe (Left (Nothing, NotReadable)) Right $
                    opened a k box
            if seen /= print' program s1
                then Left (what, SawOther)
                else case what of
                    Nothing -> Right (s1, Nothing, Plain)
                    Just d ->
                        first (\r -> (what, RulesRefused r)) $
                            (,what,Counted) <$> judged d s1

{- | The group and the state at a later time with no new action. The rules are
those in force; Nothing if the program has not their version.
-}
readAt :: Program s -> Integer -> Reading s -> Maybe (Group, s)
readAt program t Reading{readGroup, readState} = do
    rules <- version program (rulesVersion (config readGroup))
    let (group, happenings) = advance clockSkew t readGroup
    pure (group, told rules happenings readState)

{- | What a server runs for an application whose data only the members read:
it takes none that it could read, so that nobody writes in clear by mistake.
-}
nothingInClear :: AppRules ()
nothingInClear =
    AppRules
        { appStart = ()
        , appChange = \_ _ -> ()
        , appJudge = \_ _ _ _ _ ->
            Left
                ( AppRefusal
                    "inClear"
                    "This group has no key, and what is written in it would be read by everybody."
                )
        }

told :: AppRules s -> [Happening] -> s -> s
told rules happenings s = List.foldl' (flip (appChange rules)) s happenings

applied :: Move -> Maybe Value
applied m = case moved m of
    App d -> Just d
    _ -> Nothing

opened :: Action -> GroupKey -> Text -> Maybe Body
opened a k box = do
    text <- bytes64 box >>= openContent (placeOf a) k (signer a)
    decodeStrict text >>= parseMaybe body
  where
    body = withObject "body" $ \o -> do
        exactKeys "body" ["seen", "what"] o
        Body <$> o .: "seen" <*> o .: "what"

-- ----------------------------------------------------------
-- Writing
-- ----------------------------------------------------------

-- | What has to be new and random every time.
data Fresh = Fresh
    { freshKey :: GroupKey
    , freshNonce :: ByteString
    -- ^ 24 bytes
    }

-- | Why an action is not signed.
data Unwritten
    = Unread Stopped
    | -- | The application would refuse it: it would count for nothing
      Refused AppRefusal
    | -- | A member's KEL is missing, or a key is no Ed25519 key
      NoCopyFor [Text]
    deriving stock (Eq, Show)

-- | What the genesis of a group that has a key carries.
found :: Text -> Holder -> Fresh -> Maybe Locking
found founder holder Fresh{freshKey} = do
    c <- make (Place founder "") Nothing [holder] freshKey
    pure noLocking{keyChange = Just c}

{- | What an honest member's program puts beside a payload signed at this
time (Lean @write@): what the application is given and the fingerprint of the
state, locked with the key in force, or with a new one that it brings when
others should read than before, or when the last change was not right.
-}
write
    :: Program s
    -> Reader
    -> Map Text MemberKel
    -> Chain
    -> Reading s
    -> Fresh
    -> Move
    -> Maybe Value
    -> Either Unwritten Locking
write program me kels chain Reading{..} Fresh{..} m given = do
    rules <-
        maybe
            (Left (Unread (TooOld (stepRules stepped) (head chain))))
            Right
            (version program (stepRules stepped))
    let s1 = told rules (passed stepped) readState
    case given of
        Nothing -> pure ()
        Just d ->
            either (Left . Refused) (const (Right ())) $
                appJudge
                    rules
                    (stepThreshold stepped)
                    (stepView stepped)
                    (mover m)
                    d
                    s1
    holders <- maybe noCopies Right (holdersOf kels readers)
    (keyChange, k) <- case readKeys of
        Held{heldKey} : _
            | lastGood && chainLocked chain == Just holders ->
                Right (Nothing, heldKey)
        _ -> do
            c <-
                maybe noCopies Right $
                    make place (listToMaybe readKeys) holders freshKey
            Right (Just c, freshKey)
    let text =
            LB.toStrict . encode $
                object ["seen" .= print' program s1, "what" .= given]
    pure
        Locking
            { keyChange
            , content =
                text64 <$> lockContent place k (readerId me) freshNonce text
            }
  where
    stepped = step clockSkew readGroup m
    readers =
        members (groupRoster (fst (advance clockSkew (moveTime m) readGroup)))
            <> [x | Add x <- [moved m]]
    place = Place (chainId chain) (head chain)
    noCopies = Left (NoCopyFor [x | x <- readers, x `Map.notMember` kels])
