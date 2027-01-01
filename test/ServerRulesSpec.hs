{- |
Module      : ServerRulesSpec
Description : Time, the application and replay at the server
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

The store and the HTTP server with a clock that the test moves and an
application that can refuse: what is refused stores nothing, what is
admitted is replayed the same on reopening and by a member who holds
only the fetched KELs.
-}
module ServerRulesSpec (spec) where

import Control.Exception (SomeException, try)
import Control.Monad ((>=>))
import Data.Aeson (FromJSON, ToJSON, Value (..), object, (.=))
import Data.Aeson.Encoding (encodingToLazyByteString)
import Data.Either (isLeft)
import Data.IORef (IORef, newIORef, readIORef, writeIORef)
import Data.List (isInfixOf)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust)
import Data.Text (Text)
import Database.SQLite.Simple (withConnection)
import GroupFixtures
    ( actWith
    , closeTestKels
    , genMemberOf
    , groupOf
    , openCheckedKels
    , openTestKels
    , testKey
    )
import GroupStoreSpec (insertRow, memberTable)
import KelGroups.App
    ( AppRefusal (..)
    , AppRules (..)
    , Change (..)
    , Happening (..)
    , noApp
    )
import KelGroups.Group
    ( Admission (..)
    , Config (..)
    , GroupRefusal (..)
    , Mutation (..)
    , Payload (..)
    , ThresholdRule (..)
    , actionAnchor
    , noLocking
    )
import KelGroups.Kel (MemberKel, replayKel)
import KelGroups.Kel.Codec (encodeSignedEvent)
import KelGroups.Kel.Store
    ( MemberKels
    , admitAction
    , lookupApplication
    , lookupMemberKel
    , submitMemberEvent
    , withRules
    )
import KelGroups.Replay
    ( ReplayError (..)
    , advanceTo
    , replayGroup
    )
import KelGroups.Server (kelApp)
import Keri.Event (eventDigest)
import Keri.Kel (SignedEvent (..))
import MemberKelFixtures (Chain (..), genRotChain)
import MemberKelServerSpec (Srv (..), request)
import MemberKelStoreSpec (dumpTables, withDb)
import Network.HTTP.Client qualified as HC
import Network.Wai.Handler.Warp qualified as Warp
import ServerFixtures (testAccess, withoutSaid)
import System.Directory (copyFile)
import Test.Hspec
    ( Spec
    , describe
    , expectationFailure
    , it
    , shouldBe
    , shouldSatisfy
    )
import Test.QuickCheck (generate)

config :: Config
config = Config 1000 600 (MoreThan 1 2) 1

{- | Keeps the membership changes it is told of and the data it
accepts, and refuses the data @"no"@.
-}
rules :: AppRules [Text]
rules =
    AppRules
        { appStart = []
        , appChange = \h s -> s <> [described (change h)]
        , appJudge = \_ _ _ who d s ->
            if d == String "no"
                then Left (AppRefusal "unwelcome" "no is no")
                else Right (s <> ["data from " <> who])
        }
  where
    described = \case
        Added _ -> "added"
        Removed _ -> "removed"
        Granted _ -> "granted"
        Revoked _ -> "revoked"
        WentSilent _ -> "silent"
        CameBack _ -> "back"
        Configured -> "configured"

-- | A store on a file with the test's clock.
data Bench = Bench
    { bKels :: MemberKels [Text]
    , bClock :: IORef Integer
    , bPath :: FilePath
    }

-- | A founder and two more members, hosted; the clock at 1000.
data Cast = Cast
    { alice :: Chain
    , bob :: Chain
    , carol :: Chain
    }

withBench :: (Bench -> Cast -> IO a) -> IO a
withBench k = withDb $ \path -> do
    clock <- newIORef 1000
    kels <- openTestKels rules (readIORef clock) path
    founder <- generate genRotChain
    cast <-
        Cast
            <$> pure founder
            <*> generate (genMemberOf (chPrefix founder))
            <*> generate genRotChain
    mapM_
        (\se -> submitMemberEvent kels se >>= either (fail . show) pure)
        (chEvents (alice cast) <> chEvents (bob cast) <> chEvents (carol cast))
    r <- k (Bench kels clock path) cast
    closeTestKels kels
    pure r

-- | A member's KEL extended with an action signed at @t@.
signing
    :: Integer
    -> Maybe (Text, Text)
    -> Payload
    -> Chain
    -> (SignedEvent, Chain)
signing t at pl = actWith [actionAnchor t at pl noLocking]

admitOk :: Bench -> SignedEvent -> IO Admission
admitOk b se =
    admitAction (bKels b) se
        >>= either (fail . ("refused: " <>) . show) pure

refusal :: Bench -> SignedEvent -> IO (Maybe GroupRefusal)
refusal b se =
    either Just (const Nothing) <$> admitAction (bKels b) se

{- | Alice founds the group and adds Bob, who says @"yes"@: the group
id, its head, and the KELs after it.
-}
founded :: Bench -> Cast -> IO (Text, Text, Cast)
founded b cast = do
    let (g, a1) = signing 1000 Nothing (Genesis config testKey) (alice cast)
        gid = groupOf g
        (add, a2) =
            signing
                1000
                (Just (gid, eventDigest (event g)))
                (Add (chPrefix (bob cast)))
                a1
    _ <- admitOk b g
    ad <- admitOk b add
    let (said, b1) =
            signing
                1000
                (Just (gid, admittedHead ad))
                (App "yes")
                (bob cast)
    sd <- admitOk b said
    pure (gid, admittedHead sd, cast{alice = a2, bob = b1})

kelsOf :: Bench -> [Chain] -> IO (Map.Map Text MemberKel)
kelsOf b chains = do
    found <- mapM (lookupMemberKel (bKels b) . chPrefix) chains
    pure $
        Map.fromList
            [ (chPrefix c, kel)
            | (c, Just kel) <- zip chains found
            ]

spec :: Spec
spec = describe "server rules" $ do
    it "refuses a time the clock does not tolerate, storing nothing" $
        withBench $ \b cast -> do
            (gid, hd, cast') <- founded b cast
            writeIORef (bClock b) 2000
            let at t =
                    fst $
                        signing t (Just (gid, hd)) Present (alice cast')
            -- but the time of the answer, which is signed
            let stored =
                    filter ((/= "last_answer") . fst)
                        <$> withConnection (bPath b) dumpTables
            before <- stored
            refusal b (at 999) >>= (`shouldBe` Just TimeBeforeLast)
            refusal b (at 1699) >>= (`shouldBe` Just TimeTooOld)
            refusal b (at 2001) >>= (`shouldBe` Just TimeAhead)
            after <- stored
            after `shouldBe` before
            refusal b (at 1700) >>= (`shouldBe` Nothing)

    it
        "takes nothing that asks for rules the server has not, storing nothing"
        $ withBench
        $ \b0 cast -> do
            let b = b0{bKels = withRules (<= 2) (bKels b0)}
                newer n = Propose (Configure config{rulesVersion = n})
            (gid, hd, cast') <- founded b cast
            before <- withConnection (bPath b) dumpTables
            let asks n = fst $ signing 1000 (Just (gid, hd)) (newer n) (alice cast')
                kept = filter ((/= "last_answer") . fst)
            refusal b (asks 3) >>= (`shouldBe` Just (RulesNotHere 3))
            after <- withConnection (bPath b) dumpTables
            kept after `shouldBe` kept before
            -- a server that had them took the question: this one takes no yes to it
            let (asked, a) = signing 1000 (Just (gid, hd)) (newer 3) (alice cast')
                asked' = eventDigest (event asked)
            _ <- admitOk b0 asked
            refusal b (fst $ signing 1000 (Just (gid, asked')) (Approve asked') a)
                >>= (`shouldBe` Just (RulesNotHere 3))
            -- and goes on beside it, also to the rules it has
            let (known, a') = signing 1000 (Just (gid, asked')) (newer 2) a
                known' = eventDigest (event known)
            _ <- admitOk b known
            refusal
                b
                (fst $ signing 1000 (Just (gid, known')) (Approve known') a')
                >>= (`shouldBe` Nothing)

    it "answers an application refusal with its class, storing nothing" $
        withBench $ \b cast -> do
            (gid, hd, cast') <- founded b cast
            let (no, _) =
                    signing 1000 (Just (gid, hd)) (App "no") (alice cast')
            mgr <- HC.newManager HC.defaultManagerSettings
            before <- withConnection (bPath b) dumpTables
            state <- fmap snd <$> lookupApplication (bKels b) gid
            answer <-
                Warp.testWithApplication
                    (kelApp <$> testAccess <*> pure (bKels b) <*> pure Nothing)
                    $ \port ->
                        request
                            (Srv port mgr (lookupMemberKel (bKels b)))
                            "POST"
                            "/actions"
                            ( Just $
                                encodingToLazyByteString $
                                    encodeSignedEvent no
                            )
            fst answer `shouldBe` 422
            withoutSaid (snd answer)
                `shouldBe` object
                    [ "error" .= ("unwelcome" :: Text)
                    , "detail" .= ("no is no" :: Text)
                    ]
            after <- withConnection (bPath b) dumpTables
            after `shouldBe` before
            unmoved <- fmap snd <$> lookupApplication (bKels b) gid
            unmoved `shouldBe` state
            state
                `shouldBe` Just ["added", "added", "data from " <> chPrefix (bob cast)]

    it "replays the same application state on reopening, without a clock" $
        withBench $ \b cast -> do
            (gid, _, _) <- founded b cast
            live <- lookupApplication (bKels b) gid
            again <- openTestKels rules (pure 1000000) (bPath b)
            reopened <- lookupApplication again gid
            closeTestKels again
            fmap snd reopened `shouldBe` fmap snd live
            fmap fst reopened `shouldBe` fmap fst live

    it "refuses to open when the application refuses the history" $
        withBench $ \b cast -> do
            _ <- founded b cast
            let strict =
                    rules
                        { appJudge = \_ _ _ _ _ _ ->
                            Left (AppRefusal "never" "never")
                        }
            opened strict (bPath b) >>= (`shouldFailWith` "never")

    it
        "tells the application the time the action was signed at, the same \
        \at submission and when the history is read again"
        $ withBench
        $ \b cast -> do
            (gid, hd, cast') <- founded b cast
            let closes = 1100
                -- data is taken up to an instant
                dated =
                    rules
                        { appJudge = \t th view who d s ->
                            if t > closes
                                then Left (AppRefusal "closed" "too late")
                                else appJudge rules t th view who d s
                        }
                order t at chain =
                    signing t (Just (gid, at)) (App "order") chain
                submit kels = admitAction kels
                stateOf kels = fmap snd <$> lookupApplication kels gid
            live <- openTestKels dated (readIORef (bClock b)) (bPath b)
            -- the server's clock is past the instant for both
            writeIORef (bClock b) 1200
            refused <- submit live (fst (order (closes + 1) hd (alice cast')))
            either Just (const Nothing) refused
                `shouldBe` Just
                    (ApplicationRefused (AppRefusal "closed" "too late"))
            let (onTime, a') = order closes hd (alice cast')
            taken <- submit live onTime >>= either (fail . show) pure
            said <- stateOf live
            closeTestKels live
            again <- openTestKels dated (pure 1000000) (bPath b)
            stateOf again >>= (`shouldBe` said)
            closeTestKels again
            -- the late one, taken by a server that asks no time
            lenient <- openTestKels rules (readIORef (bClock b)) (bPath b)
            let (late, _) = order (closes + 1) (admittedHead taken) a'
            _ <- submit lenient late >>= either (fail . show) pure
            closeTestKels lenient
            opened dated (bPath b) >>= (`shouldFailWith` "closed")

    it "refuses to open on actions recorded without a time" $
        withBench $ \b cast -> do
            let old =
                    object
                        ["payload" .= object ["t" .= ("genesis" :: Text)]]
                (se, _) = actWith [old] (alice cast)
            withRow b se (opened noApp >=> (`shouldFailWith` "without a time"))

    it "shows later silences without recording them" $
        withBench $ \b cast -> do
            (gid, _, _) <- founded b cast
            Just live <- lookupApplication (bKels b) gid
            let (_, later) = advanceTo rules 2001 live
            later `shouldBe` snd live <> ["silent"]

    describe
        "neither opens a database nor replays fetched KELs holding what the \
        \rules refuse:"
        $ do
            let founds = Genesis config testKey
                stored name word choose = it name $ withBench $ \b cast -> do
                    (gid, hd, cast') <- founded b cast
                    dave <- generate (genMemberOf (chPrefix (carol cast)))
                    mapM_
                        (\se -> submitMemberEvent (bKels b) se >>= either (fail . show) pure)
                        (chEvents dave)
                    let (who, at, pl) = choose cast' dave
                        (se, after) =
                            signing 1000 (if at then Just (gid, hd) else Nothing) pl who
                    refusal b se >>= (`shouldSatisfy` isJust)
                    kels <-
                        kelsOf b [alice cast', bob cast', carol cast', dave]
                    kel <- either (fail . show) pure $ case chEvents after of
                        e : es -> replayKel e es
                        [] -> error "no events"
                    let theirs = if at || chPrefix who == gid then gid else chPrefix who
                    (() <$)
                        ( replayGroup
                            rules
                            (Map.insert (chPrefix who) kel kels)
                            theirs
                            (eventDigest (event se))
                        )
                        `shouldSatisfy` isLeft
                    withRow b se (opened rules >=> (`shouldFailWith` word))
            stored "a founder who founds again" "founded twice" $
                \cast _ -> (alice cast, False, founds)
            stored "somebody made for the group who founds" "NotAFounder" $
                \cast _ -> (bob cast, False, founds)
            stored "another founder added" "MadeForAnotherGroup" $
                \cast _ -> (alice cast, True, Add (chPrefix (carol cast)))
            stored "somebody made for another group added" "MadeForAnotherGroup" $
                \cast dave -> (alice cast, True, Add (chPrefix dave))

    it "rebuilds a group from the fetched KELs alone" $
        withBench $ \b cast -> do
            (gid, hd, cast') <- founded b cast
            -- a group of Carol's own, in KELs that are fetched too
            let (other, _) =
                    signing 1000 Nothing (Genesis config testKey) (carol cast')
            _ <- admitOk b other
            kels <- kelsOf b [alice cast', bob cast', carol cast']
            live <- lookupApplication (bKels b) gid
            either (const Nothing) Just (replayGroup rules kels gid hd)
                `shouldBe` live
            partial <- kelsOf b [alice cast']
            case replayGroup rules partial gid hd of
                Left (ReplayGap _) -> pure ()
                other' -> expectationFailure (show (() <$ other'))
  where
    -- a copy of the file with one row more that no server took
    withRow b se k = withDb $ \copy -> do
        copyFile (bPath b) copy
        withConnection copy $ \c -> do
            table <- memberTable c
            insertRow c table se
        k copy
    opened
        :: (ToJSON s, FromJSON s)
        => AppRules s -> FilePath -> IO (Either SomeException ())
    opened r path =
        try $
            openCheckedKels r (pure 1000) path
                >>= closeTestKels
    shouldFailWith result word =
        either (Just . show) (const Nothing) result
            `shouldSatisfy` maybe False (word `isInfixOf`)
