{-# LANGUAGE RecordWildCards #-}

{- |
Module      : ReadAccessServerSpec
Description : Who may read what, over real HTTP
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

Drives the reading endpoints, the challenge and the session through
warp and http-client against the member KEL store on a real SQLite
file. Every event is legitimately signed. The clock of the readers is
set by the test.
-}
module ReadAccessServerSpec (spec) where

import Control.Concurrent (threadDelay)
import Control.Concurrent.Async (mapConcurrently)
import Control.Exception (bracket, finally, try)
import Control.Monad (forM, unless)
import Data.Aeson (Value (..), object, toJSON, (.=))
import Data.Aeson.Encoding (encodingToLazyByteString)
import Data.Aeson.Key qualified as Key
import Data.Aeson.KeyMap qualified as KM
import Data.Foldable (find)
import Data.IORef (IORef, newIORef, readIORef, writeIORef)
import Data.List (nub, sort)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import GroupFixtures
    ( actWith
    , approvePayload
    , closeTestKels
    , genMember
    , genMemberOf
    , genMultiKeyMember
    , groupOf
    , memberPayload
    , openTestKels
    , testKey
    , testTime
    , withTestKey
    )
import GroupWorld
    ( Intent (..)
    , World (..)
    , act
    , found
    , headIn
    , hostIn
    , signAt
    , worldOf
    )
import KelGroups.Access (Limits (..), defaultLimits, newAccess)
import KelGroups.App (noApp)
import KelGroups.Kel.Codec (encodeSignedEvent)
import KelGroups.Kel.Store
    ( lookupMemberKel
    )
import KelGroups.Server (kelApp)
import KelGroups.ServerKey (serverKeyText)
import Keri.Crypto.Ed25519 qualified as Ed25519
import Keri.Event (Event (..), eventDigest)
import Keri.Kel (SignedEvent (..))
import MemberKelFixtures
    ( Chain (..)
    , KeySet (..)
    , genKeyPair
    , genKeySetSized
    , rotateChain
    )
import MemberKelServerSpec (fetched, freePort, postKel, refused)
import MemberKelStoreSpec (withDb, withKels)
import Network.HTTP.Client qualified as HC
import Network.Wai.Handler.Warp qualified as Warp
import ServerFixtures
import System.Process
    ( CreateProcess (..)
    , StdStream (..)
    , proc
    , terminateProcess
    , withCreateProcess
    )
import Test.Hspec (Spec, describe, it, shouldBe)
import Test.Hspec.QuickCheck (modifyMaxSuccess, prop)
import Test.QuickCheck
    ( Gen
    , Property
    , conjoin
    , counterexample
    , elements
    , forAll
    , generate
    , ioProperty
    , (.&&.)
    , (===)
    )

-- --------------------------------------------------------
-- A server whose clock the test sets, and a small world
-- --------------------------------------------------------

-- | A server with these limits; the readers' clock is the reference.
withDoor :: Limits -> (Srv -> IORef Integer -> IO a) -> IO a
withDoor limits run = withDb $ \path -> withKels path $ \kels -> do
    mgr <- HC.newManager HC.defaultManagerSettings
    ref <- newIORef testTime
    access <- newAccess limits serverName (readIORef ref)
    Warp.testWithApplication
        (pure (kelApp access kels Nothing))
        ( \port ->
            run
                Srv{srvPort = port, srvMgr = mgr, srvStored = lookupMemberKel kels}
                ref
        )

withServerAt :: (Srv -> IORef Integer -> IO a) -> IO a
withServerAt = withDoor defaultLimits

{- | @a@ founded a group and added @b@; @u@ and @n@ are hosted and in
no group; @x@ is not hosted.
-}
data Party = Party
    { a :: Chain
    , b :: Chain
    , u :: Chain
    , n :: Chain
    , x :: Chain
    }
    deriving stock (Show)

-- | A founder and identities made to join their group.
genParty :: Gen Party
genParty = do
    a <- genMember
    let mine = genMemberOf (chPrefix a)
    Party a <$> mine <*> mine <*> mine <*> mine

-- | A group that no server has.
nowhere :: Text
nowhere = "Enot-a-group"

-- | The world of a party, and the group's id.
partyWorld :: Party -> (Text, World)
partyWorld Party{..} =
    let w0 = worldOf [a, b, u, n] [x]
        (g, w1) = found (chPrefix a) w0
    in  (g, act g (chPrefix a) (IAdd (chPrefix b)) w1)

-- | Send events as a client would; a refusal fails the setup.
send :: Srv -> [SignedEvent] -> IO ()
send srv = mapM_ $ \se -> do
    (st, body) <- case event se of
        Interaction{} -> postAction srv se
        _ -> postKel srv se
    unless (st == 200) $ fail ("setup refused: " <> show body)

postAction :: Srv -> SignedEvent -> IO (Int, Value)
postAction srv =
    request srv "POST" "/actions"
        . Just
        . encodingToLazyByteString
        . encodeSignedEvent

-- | The party on the server.
staged :: Srv -> Party -> IO (Text, World)
staged srv p = do
    let (g, w) = partyWorld p
    send srv (wLog w)
    pure (g, w)

-- | Carry the world on and send what that signed.
grow :: Srv -> World -> (World -> World) -> IO World
grow srv w f = do
    let w' = f w
    send srv (drop (length (wLog w)) (wLog w'))
    pure w'

-- | An identity as the world has it now.
now :: World -> Chain -> Chain
now w c = fromMaybe c (Map.lookup (chPrefix c) (wIds w))

-- | Replace an identity's key, on the server and in the world.
rekey :: Srv -> World -> Chain -> IO (World, Chain)
rekey srv w c = do
    keys <- generate (genKeySetSized 1)
    let (rot, c') = rotateChain keys (now w c)
    send srv [rot]
    let turned = w{wIds = Map.insert (chPrefix c) c' (wIds w)}
    pure ((hostIn (chPrefix c) turned){wLog = wLog w}, c')

-- | An action of this identity in the group, of its own data.
appIn :: Srv -> Text -> World -> Chain -> IO World
appIn srv g w c = grow srv w (act g (chPrefix c) (IApp (String "here")))

-- | The events of an identity in a world, oldest first.
eventsIn :: World -> Chain -> [SignedEvent]
eventsIn w = chEvents . now w

digestOf :: SignedEvent -> Text
digestOf = eventDigest . event

groupPath :: Text -> String
groupPath g = "/groups/" <> T.unpack g

historyPath :: Text -> Chain -> String
historyPath g c = groupPath g <> "/kel/" <> T.unpack (chPrefix c)

ownPath :: Chain -> String
ownPath c = "/kel/" <> T.unpack (chPrefix c)

-- | A 200 history, by digests.
digests :: (Int, Value) -> (Int, Either String [Text])
digests = fmap (fmap (map digestOf) . fetched)

history :: [SignedEvent] -> (Int, Either String [Text])
history ses = (200, Right (map digestOf ses))

field :: Text -> Value -> Maybe Value
field k = \case
    Object o -> KM.lookup (Key.fromText k) o
    _ -> Nothing

-- | The tip the index states for an identity.
indexTip :: Chain -> (Int, Value) -> Maybe Value
indexTip c (_, body) = case field "kels" body of
    Just (Array entries) ->
        find ((== Just (String (chPrefix c))) . field "prefix") entries
            >>= field "tip"
    _ -> Nothing

headOfBody :: (Int, Value) -> (Int, Maybe Value)
headOfBody = fmap (field "head")

firstKey :: Chain -> Ed25519.KeyPair
firstKey c = case ksPairs (chCurrent c) of
    k : _ -> k
    [] -> error "no key"

-- | A sign-in of @c@ with its key, the text built by @text@.
signedProof
    :: Srv
    -> Chain
    -> (Text -> Text -> Text)
    -- ^ host and challenge to the signed text
    -> IO (Int, Value)
signedProof srv c text = do
    ch <- challenge srv
    postSession srv [] $
        proofBody (firstKey c) (chPrefix c) ch $
            TE.encodeUtf8 (text (hostName srv) ch)

-- | The text of a proof by @c@, as documented.
honest :: Chain -> Text -> Text -> Text
honest c host ch = TE.decodeUtf8 (proofText host (chPrefix c) ch)

-- | The answer to a proof made now for a challenge made earlier.
answering :: Srv -> Chain -> Text -> IO (Int, Value)
answering srv c ch =
    postSession srv [] $
        proofBody (firstKey c) (chPrefix c) ch $
            proofText (hostName srv) (chPrefix c) ch

status :: (Int, Value) -> Int
status = fst

-- --------------------------------------------------------
-- Spec
-- --------------------------------------------------------

spec :: Spec
spec = describe "reading is for members" $ modifyMaxSuccess (const 5) $ do
    groupSpec
    historySpec
    signInSpec
    boundsSpec
    actionSpec
    executableSpec

party :: Check -> Property
party run = forAll genParty $ \p -> ioProperty $ withServerAt $ \srv clock ->
    run srv clock p

type Check = Srv -> IORef Integer -> Party -> IO Property

groupSpec :: Spec
groupSpec = describe "a group" $ do
    prop
        "an unsigned read is refused alike whether the group exists or not"
        $ party
        $ \srv _ p -> do
            (g, _) <- staged srv p
            there <- request srv "GET" (groupPath g) Nothing
            absent <- request srv "GET" (groupPath nowhere) Nothing
            made <- getAs srv "made-up-session" (groupPath g)
            pure $
                refused 401 "notSignedIn" there
                    .&&. fmap withoutSaid absent === fmap withoutSaid there
                    .&&. made === there

    prop "a member reads the group, its head and its index" $
        party $ \srv _ p@Party{..} -> do
            (g, w) <- staged srv p
            r <- getSigned srv (now w b) (groupPath g)
            pure $ headOfBody r === (200, String <$> headIn g w)

    prop
        "somebody who is no member is refused alike whether the group \
        \exists or not"
        $ party
        $ \srv _ p@Party{..} -> do
            (g, w) <- staged srv p
            s <- signIn srv (now w u)
            there <- getAs srv s (groupPath g)
            absent <- getAs srv s (groupPath nowhere)
            pure $
                refused 403 "notAMember" there
                    .&&. fmap withoutSaid absent === fmap withoutSaid there

    prop "somebody added reads from the add on" $
        party $ \srv _ p@Party{..} -> do
            (g, w) <- staged srv p
            s <- signIn srv (now w n)
            before <- getAs srv s (groupPath g)
            _ <- grow srv w (act g (chPrefix a) (IAdd (chPrefix n)))
            after <- getAs srv s (groupPath g)
            pure $
                refused 403 "notAMember" before
                    .&&. status after === 200

    prop "somebody removed stops reading, with the session they had" $
        party $ \srv _ p@Party{..} -> do
            (g, w) <- staged srv p
            s <- signIn srv (now w b)
            before <- getAs srv s (groupPath g)
            w1 <- grow srv w (act g (chPrefix a) (IRemove (chPrefix b)))
            after <- getAs srv s (groupPath g)
            theirs <- getAs srv s (historyPath g a)
            increment <- getAs srv s (historyPath g a <> "?after=0")
            own <- getAs srv s (ownPath b)
            pure $
                status before === 200
                    .&&. refused 403 "notAMember" after
                    .&&. refused 403 "notAMember" theirs
                    .&&. refused 403 "notAMember" increment
                    .&&. digests own === history (eventsIn w1 b)

    prop "somebody who leaves stops reading" $
        party $ \srv _ p@Party{..} -> do
            (g, w) <- staged srv p
            s <- signIn srv (now w b)
            _ <- grow srv w (act g (chPrefix b) ILeave)
            after <- getAs srv s (groupPath g)
            pure $ refused 403 "notAMember" after

    prop "replacing a key ends the sessions made with the old one" $
        party $ \srv _ p@Party{..} -> do
            (g, w) <- staged srv p
            old <- signIn srv (now w b)
            (_, b') <- rekey srv w b
            group <- getAs srv old (groupPath g)
            own <- getAs srv old (ownPath b)
            withOld <- signedProof srv (now w b) (honest b)
            new <- getSigned srv b' (groupPath g)
            pure $
                refused 401 "notSignedIn" group
                    .&&. refused 401 "notSignedIn" own
                    .&&. refused 401 "notProven" withOld
                    .&&. status new === 200

    it "a silent member is still a member and reads" $ do
        c <- generate genMember
        d <- generate (genMemberOf (chPrefix c))
        silentReads c d

    it
        "who is an admin and who is a member is judged by the clock, \
        \before anybody signs again"
        $ do
            c <- generate genMember
            let mine = generate (genMemberOf (chPrefix c))
            d <- mine
            e <- mine
            f <- mine
            electedReads c d e f =<< mine

{- | @c@ founds a group whose members go silent after 901 seconds and adds
@d@, @f@ and @k@, who a thousand seconds later elect @d@. Nobody signs after that
when @d@ asks for the history of @e@, made to join the group: refused while the
election waits, answered once its time is over. Then @d@ removes @k@, who reads
the group until the time of that is over, and not after.
-}
electedReads :: Chain -> Chain -> Chain -> Chain -> Chain -> IO ()
electedReads c d e f k = withDb $ \path -> do
    ref <- newIORef testTime
    bracket (openTestKels noApp (readIORef ref) path) closeTestKels $
        \kels -> do
            mgr <- HC.newManager HC.defaultManagerSettings
            access <- newAccess defaultLimits serverName (readIORef ref)
            Warp.testWithApplication (pure (kelApp access kels Nothing)) $
                \port -> do
                    let srv = Srv port mgr (lookupMemberKel kels)
                        at t pl = ["payload" .= pl, "time" .= (t :: Integer)]
                        config =
                            object
                                [ "silence" .= (901 :: Int)
                                , "wait" .= (301 :: Int)
                                , "threshold"
                                    .= object
                                        [ "t" .= ("moreThan" :: Text)
                                        , "num" .= (1 :: Int)
                                        , "den" .= (2 :: Int)
                                        ]
                                ]
                        genesis =
                            object . at testTime $
                                object
                                    [ "t" .= ("genesis" :: Text)
                                    , "config" .= config
                                    , "server" .= serverKeyText testKey
                                    ]
                        (se, c1) = actWith [genesis] c
                        g = groupOf se
                        acts t h pl =
                            actWith [object $ ["group" .= g, "prev" .= h] <> at t pl]
                        (se1, c2) =
                            acts testTime (digestOf se) (memberPayload "add" (chPrefix d)) c1
                        (se2, c3) =
                            acts testTime (digestOf se1) (memberPayload "add" (chPrefix f)) c2
                        (seK, _) =
                            acts testTime (digestOf se2) (memberPayload "add" (chPrefix k)) c3
                        -- nobody silent can be elected
                        (se3, d1) =
                            acts 2000 (digestOf seK) (object ["t" .= ("present" :: Text)]) d
                        (se4, f1) =
                            acts 2000 (digestOf se3) (memberPayload "elect" (chPrefix d)) f
                        (se5, d2) =
                            acts 2000 (digestOf se4) (approvePayload (digestOf se4)) d1
                        (se6, k1) =
                            acts 2000 (digestOf se5) (approvePayload (digestOf se4)) k
                        -- the only admin who is not silent removes @k@
                        (se7, d3) =
                            acts 2700 (digestOf se6) (memberPayload "remove" (chPrefix k)) d2
                        (se8, d4) =
                            acts 2700 (digestOf se7) (approvePayload (digestOf se7)) d3
                    send srv $
                        concatMap chEvents [c, d, e, f, k] <> [se, se1, se2, seK]
                    writeIORef ref 2000
                    send srv [se3, se4, se5, se6]
                    (waiting, _) <- getSigned srv d2 (historyPath g e)
                    (fellow, _) <- getSigned srv f1 (historyPath g e)
                    writeIORef ref 2700
                    (elected, _) <- getSigned srv d2 (historyPath g e)
                    (still, _) <- getSigned srv f1 (historyPath g e)
                    [waiting, fellow, elected, still]
                        `shouldBe` [404, 404, 200, 404]
                    send srv [se7, se8]
                    (leaving, _) <- getSigned srv k1 (groupPath g)
                    writeIORef ref 3400
                    (gone, _) <- getSigned srv k1 (groupPath g)
                    (stays, _) <- getSigned srv d4 (groupPath g)
                    [leaving, gone, stays] `shouldBe` [200, 403, 200]

{- | @c@ founds a group whose members go silent after 301 seconds, adds
@d@, and signs a sign of presence a thousand seconds later.
-}
silentReads :: Chain -> Chain -> IO ()
silentReads c d = withDb $ \path -> do
    ref <- newIORef testTime
    bracket (openTestKels noApp (readIORef ref) path) closeTestKels $
        \kels -> do
            mgr <- HC.newManager HC.defaultManagerSettings
            access <- newAccess defaultLimits serverName (readIORef ref)
            Warp.testWithApplication (pure (kelApp access kels Nothing)) $
                \port -> do
                    let srv = Srv port mgr (lookupMemberKel kels)
                        at t pl = ["payload" .= pl, "time" .= (t :: Integer)]
                        config =
                            object
                                [ "silence" .= (301 :: Int)
                                , "wait" .= (301 :: Int)
                                , "threshold"
                                    .= object
                                        [ "t" .= ("moreThan" :: Text)
                                        , "num" .= (1 :: Int)
                                        , "den" .= (2 :: Int)
                                        ]
                                ]
                        genesis =
                            object . at testTime $
                                object
                                    [ "t" .= ("genesis" :: Text)
                                    , "config" .= config
                                    , "server" .= serverKeyText testKey
                                    ]
                        (se, c1) = actWith [genesis] c
                        g = groupOf se
                        acted t h pl =
                            object $
                                ["group" .= g, "prev" .= h] <> at t pl
                        (se1, c2) =
                            actWith
                                [ acted testTime (digestOf se) $
                                    memberPayload "add" (chPrefix d)
                                ]
                                c1
                        (se2, _) =
                            actWith
                                [ acted 2000 (digestOf se1) $
                                    object ["t" .= ("present" :: Text)]
                                ]
                                c2
                    send srv (chEvents c <> chEvents d <> [se, se1])
                    writeIORef ref 2000
                    send srv [se2]
                    (st, body) <- getSigned srv d (groupPath g)
                    st `shouldBe` 200
                    field "silent" body
                        `shouldBe` Just (toJSON [chPrefix d])

historySpec :: Spec
historySpec = describe "a history" $ do
    prop "an identity reads its own, whole, before being in any group" $
        party $ \srv _ p@Party{..} -> do
            (_, w) <- staged srv p
            r <- getSigned srv (now w n) (ownPath n)
            pure $ digests r === history (eventsIn w n)

    prop
        "nobody else reads an identity's history by its identifier, \
        \hosted or not alike"
        $ party
        $ \srv _ p@Party{..} -> do
            (_, w) <- staged srv p
            unsigned <- request srv "GET" (ownPath b) Nothing
            unsignedAbsent <- request srv "GET" (ownPath x) Nothing
            s <- signIn srv (now w a)
            fellow <- getAs srv s (ownPath b)
            absent <- getAs srv s (ownPath x)
            pure $
                refused 401 "notSignedIn" unsigned
                    .&&. unsignedAbsent === unsigned
                    .&&. refused 403 "notYourHistory" fellow
                    .&&. absent === fellow

    prop "a member reads a fellow member's whole history" $
        party $ \srv _ p@Party{..} -> do
            (g, w) <- staged srv p
            w1 <- appIn srv g w b
            (w2, _) <- rekey srv w1 b
            s <- signIn srv (now w2 a)
            theirs <- getAs srv s (historyPath g b)
            past <-
                getAs srv s $
                    historyPath g b
                        <> "?after="
                        <> show (length (eventsIn w1 b) - 1)
            index <- getAs srv s (groupPath g)
            pure $
                digests theirs === history (eventsIn w2 b)
                    .&&. digests past
                        === history (drop (length (eventsIn w1 b)) (eventsIn w2 b))
                    .&&. indexTip b index
                        === Just (String (digestOf (last (eventsIn w2 b))))

    prop
        "an admin reads whoever asks to join, and a member once they are in"
        $ party
        $ \srv _ p@Party{..} -> do
            (g, w) <- staged srv p
            (w1, n') <- rekey srv w n
            s <- signIn srv (now w1 a)
            before <- getAs srv s (historyPath g n)
            t <- signIn srv (now w1 b)
            early <- getAs srv t (historyPath g n)
            w2 <- grow srv w1 (act g (chPrefix a) (IAdd (chPrefix n')))
            after <- getAs srv t (historyPath g n)
            pure $
                digests before === history (eventsIn w1 n)
                    .&&. refused 404 "notInThisGroup" early
                    .&&. digests after === history (eventsIn w2 n)

    prop
        "somebody removed or gone is still read whole, later key \
        \replacements included, so that the group can be rebuilt"
        $ forAll ((,) <$> genParty <*> elements [True, False])
        $ \(p@Party{..}, removed) -> ioProperty $ withServerAt $ \srv _ -> do
            (g, w) <- staged srv p
            w1 <- appIn srv g w b
            w2 <-
                grow srv w1 $
                    if removed
                        then act g (chPrefix a) (IRemove (chPrefix b))
                        else act g (chPrefix b) ILeave
            (w3, _) <- rekey srv w2 b
            r <- getSigned srv (now w3 a) (historyPath g b)
            pure $ digests r === history (eventsIn w3 b)

    prop
        "an identity that never was in the group is not served to a \
        \member, hosted or not alike"
        $ party
        $ \srv _ p@Party{..} -> do
            (g, w) <- staged srv p
            s <- signIn srv (now w b)
            hosted <- getAs srv s (historyPath g u)
            absent <- getAs srv s (historyPath g x)
            pure $
                refused 404 "notInThisGroup" hosted .&&. absent === hosted

    prop
        "somebody who is no member is refused a history alike whether the \
        \group exists or not"
        $ party
        $ \srv _ p@Party{..} -> do
            (g, w) <- staged srv p
            unsigned <- request srv "GET" (historyPath g a) Nothing
            s <- signIn srv (now w u)
            there <- getAs srv s (historyPath g a)
            absent <- getAs srv s (historyPath nowhere a)
            pure $
                refused 401 "notSignedIn" unsigned
                    .&&. refused 403 "notAMember" there
                    .&&. fmap withoutSaid absent === fmap withoutSaid there

signInSpec :: Spec
signInSpec = describe "signing in" $ do
    prop "a challenge works once" $
        party $ \srv _ p@Party{..} -> do
            (_, w) <- staged srv p
            ch <- challenge srv
            first <- answering srv (now w a) ch
            again <- answering srv (now w a) ch
            pure $ status first === 200 .&&. refused 401 "notProven" again

    prop "of many sign-ins with one proof, one opens a session" $
        party $ \srv _ p@Party{..} -> do
            (_, w) <- staged srv p
            ch <- challenge srv
            rs <-
                mapConcurrently (const (answering srv (now w a) ch)) [1 .. 8 :: Int]
            pure $ sort (map status rs) === 200 : replicate 7 401

    prop "a key replaced after the challenge was asked for signs nothing" $
        party $ \srv _ p@Party{..} -> do
            (_, w) <- staged srv p
            ch <- challenge srv
            _ <- rekey srv w b
            r <- answering srv (now w b) ch
            pure $ refused 401 "notProven" r

    prop "an answer to a read is not to be kept" $
        party $ \srv _ p@Party{..} -> do
            (g, w) <- staged srv p
            s <- signIn srv (now w a)
            let cached headers path = do
                    req <-
                        HC.parseRequest $
                            "http://127.0.0.1:" <> show (srvPort srv) <> path
                    resp <- HC.httpLbs req{HC.requestHeaders = headers} (srvMgr srv)
                    pure $ lookup "Cache-Control" (HC.responseHeaders resp)
            kept <-
                mapM
                    (cached [bearer s])
                    [groupPath g, historyPath g b, ownPath a]
            refusal <- cached [] (groupPath g)
            pure $ (refusal : kept) === replicate 4 (Just "no-store")

    prop "a challenge works for one minute" $
        party $ \srv clock p@Party{..} -> do
            (_, w) <- staged srv p
            early <- challenge srv
            late <- challenge srv
            writeIORef clock (testTime + 59)
            inTime <- answering srv (now w a) early
            writeIORef clock (testTime + 60)
            tooLate <- answering srv (now w a) late
            pure $
                status inTime === 200 .&&. refused 401 "notProven" tooLate

    prop "a session lasts one hour" $
        party $ \srv clock p@Party{..} -> do
            (g, w) <- staged srv p
            s <- signIn srv (now w a)
            writeIORef clock (testTime + 3599)
            inTime <- getAs srv s (groupPath g)
            writeIORef clock (testTime + 3600)
            tooLate <- getAs srv s (groupPath g)
            pure $
                status inTime === 200
                    .&&. refused 401 "notSignedIn" tooLate

    prop
        "what is signed names the purpose, the host, the reader and the challenge"
        $ party
        $ \srv _ p@Party{..} -> do
            (_, w) <- staged srv p
            other <- challenge srv
            let me = now w a
                pfx = chPrefix me
                line = T.intercalate "\n"
                wrong =
                    [ ("the challenge alone", \_ ch -> ch)
                    ,
                        ( "another purpose"
                        , \h ch -> line ["kelgroups move", h, pfx, ch]
                        )
                    ,
                        ( "another host"
                        , \_ ch -> honest me "elsewhere.example" ch
                        )
                    , ("another reader", honest (now w b))
                    ,
                        ( "the same name on another port"
                        , \h ch -> honest me (T.takeWhile (/= ':') h <> ":1") ch
                        )
                    , ("another challenge", \h _ -> honest me h other)
                    ]
            answers <- forM wrong $ \(what, text) -> do
                r <- signedProof srv me text
                pure $ counterexample what $ refused 401 "notProven" r
            right <- signedProof srv me (honest me)
            pure $ conjoin answers .&&. status right === 200

    prop "a name the server does not answer to is refused" $
        party $ \srv _ p@Party{..} -> do
            (_, w) <- staged srv p
            let me = now w a
                host = "elsewhere.example"
            ch <- challenge srv
            r <-
                postSession srv [("Host", TE.encodeUtf8 host)] $
                    proofBody (firstKey me) (chPrefix me) ch $
                        proofText host (chPrefix me) ch
            pure $ refused 421 "wrongServerName" r

    prop
        "another's key, or an identity that is not hosted, opens nothing, \
        \answered alike"
        $ party
        $ \srv _ p@Party{..} -> do
            (_, w) <- staged srv p
            stranger <- generate genKeyPair
            let by kp c = do
                    ch <- challenge srv
                    postSession srv [] $
                        proofBody kp (chPrefix c) ch $
                            proofText (hostName srv) (chPrefix c) ch
            forged <- by stranger (now w a)
            unhosted <- by (firstKey x) x
            pure $
                refused 401 "notProven" forged .&&. unhosted === forged

    prop "one current key of an identity with several opens a session" $
        forAll genMultiKeyMember $ \c ->
            ioProperty $ withServerAt $ \srv _ -> do
                send srv (chEvents c)
                ch <- challenge srv
                let kp = last (ksPairs (chCurrent c))
                r <-
                    postSession srv [] $
                        proofBody kp (chPrefix c) ch $
                            proofText (hostName srv) (chPrefix c) ch
                pure $ status r === 200

    prop "the session is sent back as a header, never as a cookie" $
        party $ \srv _ p@Party{..} -> do
            (g, w) <- staged srv p
            s <- signIn srv (now w a)
            cookie <-
                requestWith
                    srv
                    [("Cookie", "session=" <> TE.encodeUtf8 s)]
                    "GET"
                    (groupPath g)
                    Nothing
            made <-
                HC.parseRequest $
                    "http://127.0.0.1:"
                        <> show (srvPort srv)
                        <> "/challenges"
            answered <-
                HC.httpLbs made{HC.method = "POST"} (srvMgr srv)
            pure $
                refused 401 "notSignedIn" cookie
                    .&&. lookup "Set-Cookie" (HC.responseHeaders answered)
                        === Nothing

boundsSpec :: Spec
boundsSpec = describe "what a stranger can make the server keep" $ do
    prop
        "a challenge is answered however many others were asked for since"
        $ forAll genMember
        $ \c -> ioProperty $ withServerAt $ \srv _ -> do
            send srv (chEvents c)
            first <- challenge srv
            others <- mapM (const (challenge srv)) [1 .. 1100 :: Int]
            taken <- answering srv c first
            again <- answering srv c first
            pure $
                length (nub (first : others)) === 1101
                    .&&. status taken === 200
                    .&&. refused 401 "notProven" again

    prop
        "a challenge that was used is never good again, not with a clock put back"
        $ forAll genMember
        $ \c -> ioProperty $ withServerAt $ \srv ref -> do
            send srv (chEvents c)
            first <- challenge srv
            taken <- answering srv c first
            writeIORef ref (testTime + 60)
            second <- challenge srv
            -- it drops those that are over
            other <- answering srv c second
            writeIORef ref (testTime + 58)
            again <- answering srv c first
            pure $
                status taken === 200
                    .&&. status other === 200
                    .&&. refused 401 "notProven" again

    prop "a clock that was ahead and is put right stops nobody" $
        forAll genMember $ \c -> ioProperty $ withServerAt $ \srv ref -> do
            send srv (chEvents c)
            writeIORef ref (testTime + 7200)
            ahead <- answering srv c =<< challenge srv
            writeIORef ref testTime
            right <- answering srv c =<< challenge srv
            pure $ status ahead === 200 .&&. status right === 200

    prop "a challenge that was not made here opens nothing" $
        forAll genMember $ \c -> ioProperty $ withServerAt $ \srv ref -> do
            send srv (chEvents c)
            mine <- challenge srv
            theirs <- withServerAt $ \other _ -> challenge other
            foreign_ <- answering srv c theirs
            longer <-
                answering srv c (T.replace (T.take 10 mine) "ffffffffff" mine)
            capitals <- answering srv c (T.toUpper mine)
            cut <- answering srv c (T.take 62 mine)
            writeIORef ref (testTime + 59)
            good <- answering srv c mine
            pure $
                conjoin
                    (map (refused 401 "notProven") [foreign_, longer, capitals, cut])
                    .&&. status good === 200

    prop "a proof that is refused uses no challenge up" $
        forAll genMember $ \c -> ioProperty $ withServerAt $ \srv _ -> do
            send srv (chEvents c)
            ch <- challenge srv
            stranger <- generate genKeyPair
            bad <-
                postSession srv [] $
                    proofBody stranger (chPrefix c) ch $
                        proofText (hostName srv) (chPrefix c) ch
            good <- answering srv c ch
            pure $ refused 401 "notProven" bad .&&. status good === 200

    prop "the sessions of one reader are bounded, the oldest dropped" $
        forAll genMember $ \c -> ioProperty $
            withDoor defaultLimits{heldPerReader = 2} $ \srv _ -> do
                send srv (chEvents c)
                ss <- mapM (const (signIn srv c)) [1 .. 3 :: Int]
                rs <- mapM (\s -> status <$> getAs srv s (ownPath c)) ss
                pure $ rs === [401, 200, 200]

    prop "strangers cannot push out a member, nor members a stranger" $
        forAll genParty $ \p@Party{..} -> ioProperty $
            withDoor defaultLimits{heldSessions = 2, heldStrangers = 1} $ \srv _ -> do
                (g, w) <- staged srv p
                own <- signIn srv (now w a)
                waits <- signIn srv (now w n)
                stranger <- signIn srv u
                reads_ <- getAs srv own (groupPath g)
                pushed <- getAs srv waits (ownPath n)
                mapM_ (const (signIn srv (now w b))) [1 .. 2 :: Int]
                gone <- getAs srv own (groupPath g)
                still <- getAs srv stranger (ownPath u)
                pure $
                    status reads_ === 200
                        .&&. refused 401 "notSignedIn" pushed
                        .&&. refused 401 "notSignedIn" gone
                        .&&. status still === 200

    prop "the sessions of strangers are bounded, the oldest dropped" $
        forAll genParty $ \Party{..} -> ioProperty $
            withDoor defaultLimits{heldStrangers = 2} $ \srv _ -> do
                let readers = [a, b, u]
                mapM_ (send srv . chEvents) readers
                ss <- mapM (signIn srv) readers
                rs <-
                    mapM
                        (\(c, s) -> status <$> getAs srv s (ownPath c))
                        (zip readers ss)
                pure $ rs === [401, 200, 200]

actionSpec :: Spec
actionSpec = describe "an action of somebody who is no member" $ do
    prop "is refused alike whether the group exists or not" $
        party $ \srv _ p@Party{..} -> do
            (g, w) <- staged srv p
            let by gid =
                    signAt
                        gid
                        (fromMaybe g (headIn g w))
                        (chPrefix u)
                        (IApp (String "intrusion"))
                        w
            there <- postAction srv (by g)
            absent <- postAction srv (by nowhere)
            pure $
                refused 403 "notAMember" there
                    .&&. fmap withoutSaid absent === fmap withoutSaid there

executableSpec :: Spec
executableSpec = describe "kelgroups-server" $ modifyMaxSuccess (const 1) $ do
    prop "answers to its loopback names when given no name" $
        forAll genMember $ \c -> ioProperty $ served [] $ \srv -> do
            send srv (chEvents c)
            named <- proofFrom srv c "localhost"
            numbered <- proofFrom srv c "127.0.0.1"
            other <- proofFrom srv c "elsewhere.example"
            otherPort <-
                signedFor srv c ("127.0.0.1:1" :: Text)
            pure $
                status named === 200
                    .&&. status numbered === 200
                    .&&. refused 421 "wrongServerName" other
                    .&&. refused 421 "wrongServerName" otherPort

    prop "answers to the names it is given, and to no other" $
        forAll genMember $ \c ->
            ioProperty $
                served ["--name", "groups.example"] $ \srv -> do
                    send srv (chEvents c)
                    ch <- challenge srv
                    given <-
                        postSession srv [("Host", "Groups.Example")] $
                            proofBody (firstKey c) (chPrefix c) ch $
                                proofText "groups.example" (chPrefix c) ch
                    loopback <- proofFrom srv c "127.0.0.1"
                    pure $
                        status given === 200
                            .&&. refused 421 "wrongServerName" loopback
  where
    proofFrom srv c name = do
        let host
                | name == "elsewhere.example" = name
                | otherwise = name <> ":" <> T.pack (show (srvPort srv))
        ch <- challenge srv
        postSession srv [("Host", TE.encodeUtf8 host)] $
            proofBody (firstKey c) (chPrefix c) ch $
                proofText host (chPrefix c) ch

-- | A sign-in of @c@ sent to this Host, signed for it.
signedFor :: Srv -> Chain -> Text -> IO (Int, Value)
signedFor srv c host = do
    ch <- challenge srv
    postSession srv [("Host", TE.encodeUtf8 host)] $
        proofBody (firstKey c) (chPrefix c) ch $
            proofText host (chPrefix c) ch

-- | The built executable with these arguments after port and database.
served :: [String] -> (Srv -> IO a) -> IO a
served extra run = withDb $ \db -> do
    withTestKey db
    port <- freePort
    let cp =
            (proc "kelgroups-server" ([show port, db] <> extra))
                { std_out = NoStream
                }
    withCreateProcess cp $ \_ _ _ ph -> do
        mgr <- HC.newManager HC.defaultManagerSettings
        let srv =
                Srv
                    { srvPort = port
                    , srvMgr = mgr
                    , srvStored = const (fail "no store here")
                    }
            ready :: Int -> IO ()
            ready 0 = fail "kelgroups-server did not start"
            ready k = do
                r <- try (request srv "GET" "/kel/none" Nothing)
                case r of
                    Right _ -> pure ()
                    Left (_ :: HC.HttpException) ->
                        threadDelay 100000 >> ready (k - 1)
        ready 100
        run srv `finally` terminateProcess ph
