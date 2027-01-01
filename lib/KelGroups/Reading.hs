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

To tell whether a change of key is right, a program makes every copy of it
again, which is nearly all that a reading costs. It may keep the names of the
checks that came out right ('readChecked') and give them to the next reading,
which then makes no copy of those. Signatures, promises, order, the rules and
the print of the key the reader finds in their own copy are checked as before.

A kept name cannot stand for another check, because 'checkTag' takes in all
that the check reads: everything the change says, the recipe this program
makes copies by, the action, its group and the head it goes on from, the
action that brought the key before, and for every copy the member and the two
public keys that would be used. The copies are a fixed function of these and
of the two keys of the group, and each of those two has its print in an action
named among them. Where one of these differs, the name differs and the copies
are made again. The action's digest stands for the action because the line of
actions has been checked before a reading. A change of what the check demands
needs a new recipe number, or a new label in the name (see "KelGroups.Locked").

Only right checks are named, so a list that is missing, broken or of another
history costs time and nothing else. A name holds no secret: whoever has the
history, the server too, can work out the name of a wrong change, and with
that name in the list a program takes the change for right. So the list is
kept where the reader's secrets are safe, and never comes from anybody else.
-}
module KelGroups.Reading
    ( -- * An application
      Program (..)

      -- * Reading
    , checkTag
    , Reader (..)
    , Reading (..)
    , Countersigned (..)
    , Held (..)
    , Shown (..)
    , Why (..)
    , Stopped (..)
    , readChain
    , readOn
    , keysFrom
    , readAt
    , nothingInClear

      -- * Checkpoints
    , checkpointOf
    , checkpointIsTrue
    , Uncut (..)

      -- * Writing
    , Fresh (..)
    , write
    , found
    , Unwritten (..)
    ) where

import Control.Monad (foldM, guard, unless, when)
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
import Data.ByteString qualified as B
import Data.ByteString.Lazy qualified as LB
import Data.Foldable (find, for_)
import Data.List qualified as List
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe
    ( fromMaybe
    , isJust
    , isNothing
    , listToMaybe
    , mapMaybe
    )
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import KelGroups.App (AppRefusal (..), AppRules (..), Happening)
import KelGroups.Checkpoint (canonicalJson)
import KelGroups.Group
    ( Action (..)
    , Chain
    , Checkpoint (..)
    , Config (rulesVersion)
    , Group (config, groupRoster, place)
    , Holder
    , KeyBack (..)
    , KeyChange (..)
    , KeyCopy (..)
    , KeyThen (..)
    , Locking (..)
    , Move (..)
    , Payload (Add, App, Come, Present)
    , Roster (..)
    , Stepped (..)
    , actionDigest
    , advance
    , asksForRules
    , chainActions
    , chainCheckpoint
    , chainCount
    , chainId
    , chainLocked
    , chainPeople
    , clockSkew
    , cutAt
    , emptyGroup
    , head
    , holdersOf
    , moveOf
    , noLocking
    , step
    )
import KelGroups.Kel
    ( MemberKel
    , currentKeys
    , kelPrefix
    , quantumFor
    , standing
    )
import KelGroups.Kel.Codec (exactKeys)
import KelGroups.Locked
import KelGroups.Pieces (KeyTold (..), toldBy)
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
    , save :: s -> Value
    {- ^ The whole state, for a checkpoint. All of it: what is left out is
    lost, and the group then goes on otherwise than with its history
    -}
    , load :: Value -> Maybe s
    -- ^ The inverse of 'save'
    }

-- | Who reads, and the seed of each key they have signed with.
data Reader = Reader
    { readerId :: Text
    , readerSeeds :: Map Text ByteString
    -- ^ By public key
    , readerFound :: Map Text GroupKey
    {- ^ The keys found beforehand ('keysFrom'), by the action that brought
    each, of who reads a piece of the history that is not its end
    ("KelGroups.Pieces"): in it nobody asks whether they were in the group.
    None for who reads to the end
    -}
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
    , readChecked :: Set Text
    -- ^ The names of the checks of changes of key that came out right
    , readCountersigned :: Maybe Countersigned
    {- ^ Who has signed for the keys this reader was let in with; nothing for
    a founder and in a group with no key
    -}
    }

{- | The admins who have signed for the keys a newcomer was handed (Lean
@Countersigned@). Nobody signs anything apart for it: what an admin does next
is locked with the key that admin has and says what accounts they saw, so if it
opens and agrees for the newcomer too, that admin signed for both. The newcomer
is held back in nothing by this: it is for them to know.
-}
data Countersigned = Countersigned
    { letInBy :: Text
    , signedBy :: [Text]
    -- ^ Admins when they signed, each once, the first one first
    , notSignedBy :: [Text]
    -- ^ The other admins there are, without the reader
    , enoughSigned :: Bool
    {- ^ More had signed than had not, now or at any time since the reader
    came: what is written later changes nothing of it
    -}
    }
    deriving stock (Eq, Show)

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
    | {- | What is locked in the checkpoint does not open with its key, or is
      not what this program writes there
      -}
      BadCheckpoint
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

{- | The two public keys of a member who signs with this key: what is in
their KEL beside it, and nothing if it is not there.
-}
keysFor :: Map Text MemberKel -> Holder -> Keys
keysFor kels (who, key) =
    Keys
        who
        (fromMaybe mempty (rawKey key))
        ( fromMaybe mempty $
            Map.lookup who kels >>= (`quantumFor` key) >>= bytes64
        )

-- | The bytes of a public key as KERI writes it.
rawKey :: Text -> Maybe ByteString
rawKey = either (const Nothing) (Just . raw) . Cesr.decode

placeOf :: Action -> Place
placeOf a = Place (gid a) (fromMaybe "" (prev a))

-- | Lean @Change.make@: what an honest member writes for a new key.
make
    :: Map Text MemberKel
    -> Place
    -> Maybe Held
    -> [Holder]
    -> GroupKey
    -> KeyChange
make kels at before holders k =
    KeyChange
        { keyRecipe = recipe
        , keyPrint = printOf at k
        , keyCopies =
            zipWith
                copy
                holders
                -- For what is no key the copy opens nothing: a member who has
                -- such a one must not keep the group from changing its key
                (copiesFor at k (map (keysFor kels) holders))
        , keyBack = back <$> before
        }
  where
    copy (who, key) = KeyCopy who key . text64
    back Held{heldAt, heldKey} =
        KeyBack heldAt (text64 (lockBefore at k heldKey))

printOf :: Place -> GroupKey -> Text
printOf at = text64 . fingerprint at

-- | Members whose copy opens nothing, whatever they have.
unopened :: KeyChange -> [Text]
unopened c = [copyMember x | x <- keyCopies c, copyLocked x == nothing]
  where
    nothing = text64 (B.replicate copySize 0)

{- | The key in the reader's copy among these, made in this place, whatever the
rest of the change is (Lean @mine@).
-}
myCopy :: Reader -> Place -> [KeyCopy] -> Maybe GroupKey
myCopy Reader{readerId, readerSeeds} at copies = do
    KeyCopy{copyWith, copyLocked} <-
        find ((== readerId) . copyMember) copies
    seed <- Map.lookup copyWith readerSeeds
    bytes64 copyLocked >>= openCopy at readerId seed

-- | Where the key in force at a checkpoint was made.
placeThen :: Checkpoint -> Place
placeThen Checkpoint{pointGroup, pointKey} =
    Place pointGroup (keyThenPrev pointKey)

{- | The name of one check of a change: of this action, with the change it
brings, after the key that this one before brought.
-}
checkTag
    :: Map Text MemberKel -> Action -> Maybe Held -> KeyChange -> Text
checkTag kels a before KeyChange{..} =
    text64 . checkedName $
        named recipe
            <> named keyRecipe
            <> map
                TE.encodeUtf8
                [ actionDigest a
                , gid a
                , fromMaybe "" (prev a)
                , maybe "" heldAt before
                , keyPrint
                , maybe "" backAt keyBack
                , maybe "" backLocked keyBack
                ]
            <> concatMap copy keyCopies
  where
    named Recipe{recipeName, recipeNumber} =
        map TE.encodeUtf8 [recipeName, T.pack (show recipeNumber)]
    copy KeyCopy{copyMember, copyWith, copyLocked} =
        let Keys who signing quantum = keysFor kels (copyMember, copyWith)
        in  [ TE.encodeUtf8 who
            , TE.encodeUtf8 copyWith
            , TE.encodeUtf8 copyLocked
            , signing
            , quantum
            ]

-- | Lean @brings@: the change is what the recipe makes of this key.
brings
    :: Map Text MemberKel
    -> Action
    -> Maybe Held
    -> KeyChange
    -> GroupKey
    -> Bool
brings kels a before c k =
    make kels (placeOf a) before holders k == c
  where
    holders = [(copyMember x, copyWith x) | x <- keyCopies c]

{- | Every key this reader finds, by the action that brought it: from each copy
of theirs, back from key to key (Lean @gathered@). A key that has not the
fingerprint in its action is not the one it brought. Of a history that goes on
from a checkpoint the first is the one in force there (Lean @trailFrom@).
-}
gathered
    :: Reader -> Text -> Maybe Checkpoint -> [KeyTold] -> Map Text GroupKey
gathered me g point changes =
    -- the newest first: nearly all the others are found from it
    List.foldl' own (Map.union (readerFound me) atPoint) (reverse changes)
  where
    byDigest = Map.fromList [(toldAt k, k) | k <- changes]
    atPoint = fromMaybe Map.empty $ do
        c <- point
        k <- myCopy me (placeThen c) (keyThenCopies (pointKey c))
        thatOne c k Map.empty
    -- the key in force at the checkpoint, when it is this one
    thatOne c k known =
        Map.insert (keyThenAt (pointKey c)) k known
            <$ guard (keyThenPrint (pointKey c) == printOf (placeThen c) k)
    own known it@KeyTold{toldAt, toldPrev, toldCopies}
        | toldAt `Map.member` known = known
        | otherwise =
            maybe known (from known it) $
                myCopy me (Place g toldPrev) toldCopies
    from known KeyTold{toldAt, toldPrev, toldPrint, toldBack} k
        | toldPrint == printOf at k
        , toldAt `Map.notMember` known =
            fromMaybe (Map.insert toldAt k known) $ do
                KeyBack{backAt, backLocked} <- toldBack
                before <- bytes64 backLocked >>= openBefore at k
                case (Map.lookup backAt byDigest, point) of
                    (Just b, _) ->
                        pure (from (Map.insert toldAt k known) b before)
                    (Nothing, Just c')
                        | backAt == keyThenAt (pointKey c') ->
                            thatOne c' before (Map.insert toldAt k known)
                    _ -> Nothing
        | otherwise = known
      where
        at = Place g toldPrev

{- | The keys a member of this group finds in what is told of all its changes,
to read a piece of the history with.
-}
keysFrom :: Reader -> Text -> [KeyTold] -> Map Text GroupKey
keysFrom me g = gathered me g Nothing

{- | The keys in force at the end, newest first, and whether the last change
was right. Nobody keeps to what they were told when they came in: with every
key they find now, the history is judged again from its start (Lean
@judged@), so one right change puts right whoever was told wrong. Who has
been out has none until a right one is made for them.
-}
trail
    :: Reader
    -> Map Text MemberKel
    -> Set Text
    -> Chain
    -> ([Held], Bool, Set Text)
trail me kels known chain
    | not (Map.null (readerFound me))
        || any
            ((`elem` (atPoint <> map actionDigest sinceIn)) . heldAt)
            (take 1 held) =
        (held, good, checked)
    | otherwise = ([], False, checked)
  where
    actions = chainActions chain
    point = chainCheckpoint chain
    keys = gathered me (chainId chain) point (mapMaybe toldBy actions)
    -- a checkpoint is made only where the last change was right
    begun = do
        KeyThen{keyThenAt} <- maybe [] (pure . pointKey) point
        Held keyThenAt <$> maybe [] pure (Map.lookup keyThenAt keys)
    -- the key of the checkpoint is this reader's own when it was made for them
    atPoint =
        [ keyThenAt k
        | length sinceIn == length actions
        , Just k <- [pointKey <$> point]
        , any ((== readerId me) . copyMember) (keyThenCopies k)
        ]
    (held, good, checked) =
        List.foldl' next (begun, not (null begun), Set.empty) actions
    next (before, right, names) a = case keyChange (locking a) of
        Nothing -> (before, right, names)
        Just c -> case Map.lookup (actionDigest a) keys of
            Just k
                | name `Set.member` known
                    || brings kels a prior c k ->
                    ( Held (actionDigest a) k : before
                    , True
                    , Set.insert name names
                    )
              where
                prior = listToMaybe before
                name = checkTag kels a prior c
            _ -> (before, False, names)
    sinceIn = takeWhile (maybe True toMe . keyChange . locking) (reverse actions)
    toMe c = any ((== readerId me) . copyMember) (keyCopies c)

-- ----------------------------------------------------------
-- Reading
-- ----------------------------------------------------------

{- | The group and the state of a chain, as this member reads them, who has
the KELs of everybody who is or was in it, and what they kept from earlier
readings, or nothing.
-}
readChain
    :: Program s
    -> Reader
    -> Map Text MemberKel
    -> Set Text
    -> Chain
    -> Either Stopped (Reading s)
readChain = readTo Nothing Nothing

{- | The same for a history that goes on from the reader's own checkpoint, with
what the reading it was made of said of the keys the reader was let in with:
the actions that said it are not here any more.
-}
readOn
    :: Maybe Countersigned
    -> Program s
    -> Reader
    -> Map Text MemberKel
    -> Set Text
    -> Chain
    -> Either Stopped (Reading s)
readOn = readTo Nothing

{- | Whether a checkpoint is what this history comes to there, also in what is
locked: for somebody who began from it and has the history now, or who has it
and is shown one that others signed for.
-}
checkpointIsTrue
    :: Program s
    -> Reader
    -> Map Text MemberKel
    -> Set Text
    -> Chain
    -> Checkpoint
    -> Either Stopped Bool
checkpointIsTrue program me kels known chain c
    | cutAt kels chain (pointCount c) /= Just c{pointInside = T.empty} =
        Right False
    | otherwise = do
        Reading{readState, readKeys} <-
            readTo (Just (pointCount c)) Nothing program me kels known chain
        pure $
            inside readKeys == Just (canonicalJson (save program readState))
  where
    inside held = do
        k <- heldKey <$> find ((== keyThenAt (pointKey c)) . heldAt) held
        bytes64 (pointInside c)
            >>= openWhole (Place (pointGroup c) (pointHead c)) k

{- | The same as 'readChain' as far as this place, with the keys the reader has
from the whole.
-}
readTo
    :: Maybe Int
    -> Maybe Countersigned
    -> Program s
    -> Reader
    -> Map Text MemberKel
    -> Set Text
    -> Chain
    -> Either Stopped (Reading s)
readTo upTo earlier program me kels known chain = do
    keys <- maybe (Left NoKeyYet) Right (allKeys now)
    (group0, state0) <-
        maybe (pure (emptyGroup, start program)) stood point
    (group, state, shown, countersigned) <-
        foldM
            (one keys)
            (group0, state0, [], earlier)
            (maybe id (take . subtract (maybe 0 pointCount point)) upTo actions)
    pure
        Reading
            { readGroup = group
            , readState = state
            , readKeys = now
            , readShown = reverse shown
            , lastGood = good
            , readChecked = checked
            , readCountersigned = countersigned <* chainLocked chain
            }
  where
    actions = chainActions chain
    point = chainCheckpoint chain
    -- the state there, for whoever has the key that was in force
    stood c = do
        k <-
            maybe (Left NoKeyYet) (Right . heldKey) $
                find ((== keyThenAt (pointKey c)) . heldAt) now
        maybe (Left BadCheckpoint) (Right . (pointState c,)) $
            bytes64 (pointInside c)
                >>= openWhole (Place (pointGroup c) (pointHead c)) k
                >>= decodeStrict
                >>= load program
    (now, good, checked) = trail me kels known chain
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
                ("", keyAtStart held)
                actions
    keyAtStart held = do
        c <- point
        heldKey <$> find ((== keyThenAt (pointKey c)) . heldAt) held
    rulesOf at n =
        maybe (Left (TooOld n at)) Right (version program n)
    one keys (g, s, shown, countersigned) a = do
        let m = moveOf a
            stepped = step clockSkew g m
            digest = actionDigest a
        rules <- rulesOf digest (stepRules stepped)
        let s1 = told rules (passed stepped) s
            judged =
                appJudge
                    rules
                    (moveTime m)
                    (stepThreshold stepped)
                    (stepView stepped)
                    (mover m)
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
            , countersign
                (readerId me)
                (admins (groupRoster (stepGroup stepped)))
                a
                sign
                countersigned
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

{- | Who has signed for a newcomer's keys, one action later, given the admins
there are after it (Lean @signed@, @missing@ and @enough@).
-}
countersign
    :: Text
    -> [Text]
    -> Action
    -> Shown
    -> Maybe Countersigned
    -> Maybe Countersigned
countersign me now a sign before = more <$> since
  where
    since
        | payload a == Add me = Just (Countersigned (signer a) [] [] False)
        | otherwise = before
    more c@Countersigned{signedBy, enoughSigned} =
        c
            { signedBy = signed
            , notSignedBy = missing
            , enoughSigned = enoughSigned || length missing < length signed
            }
      where
        signed
            | agrees
            , signer a `elem` now
            , signer a `notElem` (me : signedBy) =
                signedBy <> [signer a]
            | otherwise = signedBy
        missing = filter (`notElem` (me : signed)) now
    -- It opened, and its signer saw the state that is read here
    agrees = case sign of
        NotValid _ -> False
        _ -> isJust (content (locking a))

{- | The group and the state at a later time with no new action. The rules are
those in force; Nothing if the program has not their version.
-}
readAt :: Program s -> Integer -> Reading s -> Maybe (Group, s)
readAt program t Reading{readGroup, readState} = do
    let (group, happenings) = advance t readGroup
    rules <- version program (rulesVersion (config group))
    pure (group, told rules happenings readState)

{- | What a server runs for an application whose data only the members read:
it takes none that it could read, so that nobody writes in clear by mistake.
-}
nothingInClear :: AppRules ()
nothingInClear =
    AppRules
        { appStart = ()
        , appChange = \_ _ -> ()
        , appJudge = \_ _ _ _ _ _ ->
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
-- Checkpoints
-- ----------------------------------------------------------

-- | Why no checkpoint is made of the last action.
data Uncut
    = -- | What is written in the group is not locked
      InTheClear
    | {- | The last change of key was not right, or members have changed since
      it. The next action of any member puts it right
      -}
      KeyToMake
    | -- | Of these the history is missing
      WithoutHistory [Text]
    deriving stock (Eq, Show)

{- | The checkpoint of the last action, by a member who has read the group.
Everybody who has the history makes the same (Lean @one_checkpoint@, and
@can_be_cut@ that there always is one).
-}
checkpointOf
    :: Program s
    -> Map Text MemberKel
    -> Chain
    -> Reading s
    -> Either Uncut Checkpoint
checkpointOf program kels chain Reading{readGroup, readState, readKeys} = do
    madeFor <- maybe (Left InTheClear) Right (chainLocked chain)
    Held{heldAt, heldKey} <-
        maybe (Left KeyToMake) Right $ listToMaybe readKeys
    unless (map fst madeFor == Set.toAscList (Set.fromList inside)) $
        Left KeyToMake
    case [ x
         | x <- Set.toAscList (chainPeople chain)
         , isNothing (Map.lookup x kels >>= standing)
         ] of
        [] -> pure ()
        missing -> Left (WithoutHistory missing)
    clear <-
        maybe (Left KeyToMake) Right $ cutAt kels chain (chainCount chain)
    -- a last key that was not right is not held
    unless (keyThenAt (pointKey clear) == heldAt) $ Left KeyToMake
    pure
        clear
            { pointInside =
                text64 . lockWhole here heldKey $
                    canonicalJson (save program readState)
            }
  where
    here = Place (chainId chain) (head chain)
    inside = members (groupRoster readGroup)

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
    | {- | It asks for a version of the rules that this program has not: in
      force, the group could not be read with it any more
      -}
      AsksForRules Natural
    | {- | Of a member the history is missing, or with the key of somebody new
      nothing can be locked
      -}
      NoCopyFor [Text]
    deriving stock (Eq, Show)

-- | What the genesis of a group that has a key carries, by its founder.
found :: MemberKel -> Fresh -> Maybe Locking
found kel Fresh{freshKey} = do
    signing <- listToMaybe (fst (currentKeys kel))
    let founder = kelPrefix kel
        c =
            make
                (Map.singleton founder kel)
                (Place founder "")
                Nothing
                [(founder, signing)]
                freshKey
    guard (null (unopened c))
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
-- the word that the group comes somewhere carries nothing beside it
write _ _ _ _ _ _ Move{moved = Come{}} _ = Right noLocking
write program me kels chain Reading{..} Fresh{..} m given = do
    rules <-
        maybe
            (Left (Unread (TooOld (stepRules stepped) (head chain))))
            Right
            (version program (stepRules stepped))
    for_ (asksForRules readGroup (moved m)) $ \asked ->
        when (isNothing (version program asked)) $ Left (AsksForRules asked)
    let s1 = told rules (passed stepped) readState
    case given of
        Nothing -> pure ()
        Just d ->
            either (Left . Refused) (const (Right ())) $
                appJudge
                    rules
                    (moveTime m)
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
            let c = make kels here (listToMaybe readKeys) holders freshKey
            case filter (`elem` arriving) (unopened c) of
                [] -> pure ()
                who -> Left (NoCopyFor who)
            Right (Just c, freshKey)
    let text =
            LB.toStrict . encode $
                object ["seen" .= print' program s1, "what" .= given]
    pure
        Locking
            { keyChange
            , content =
                if isNothing given && moved m == Present && leaves
                    then Nothing
                    else text64 <$> lockContent here k (readerId me) freshNonce text
            }
  where
    -- A move that has come by waiting is recorded by a presence with nothing
    -- locked in it, and the server takes no other action
    leaves = place later /= place readGroup
    later = fst (advance (moveTime m) readGroup)
    stepped = step clockSkew readGroup m
    readers =
        members (groupRoster later)
            <> arriving
    arriving = [x | Add x <- [moved m]]
    here = Place (chainId chain) (head chain)
    noCopies = Left (NoCopyFor [x | x <- readers, x `Map.notMember` kels])
