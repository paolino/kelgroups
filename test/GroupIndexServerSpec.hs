{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE RecordWildCards #-}

{- |
Module      : GroupIndexServerSpec
Description : GET /groups/<gid> and GET /kel/<prefix>?after=<sn> over real HTTP
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

Drives the two read endpoints through warp and http-client against
the member KEL store on a real SQLite file, after hosting and
admitting legitimately signed events over HTTP. The expected index
is derived from what the scenario submitted and saw admitted
(signers, add targets, last admitted action, every identity's last
event), not from the server's chains; the expected suffixes from
the submitted KEL events.
-}
module GroupIndexServerSpec (spec) where

import Control.Monad (forM, unless)
import Data.Aeson (Value (..), encode, object, (.=))
import Data.Aeson.Encoding (encodingToLazyByteString)
import Data.Aeson.KeyMap qualified as KeyMap
import Data.Foldable (foldl', toList)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isNothing)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import GroupFixtures (genMember, genesisConfig, testKey, testTime)
import GroupWorld
    ( Intent (..)
    , Op (..)
    , Open (..)
    , Step (..)
    , Team (..)
    , World (..)
    , act
    , chainOf
    , genRun
    , genTeam
    , intentPayload
    , openOf
    )
import KelGroups.Group (Roster (..), roster)
import KelGroups.Kel.Codec (encodeSignedEvent)
import KelGroups.Kel.Store (lookupMemberKel)
import KelGroups.Server (kelApp)
import KelGroups.ServerKey (serverKeyText)
import Keri.Event
    ( Event (..)
    , eventDigest
    , eventPrefix
    )
import Keri.Kel (SignedEvent (..))
import MemberKelFixtures (Chain (..), genKeySet, rotateChain)
import MemberKelServerSpec
    ( Srv (..)
    , fetched
    , postKel
    , refused
    , request
    )
import MemberKelStoreSpec (withDb, withKels)
import Network.HTTP.Client qualified as HC
import Network.Wai.Handler.Warp qualified as Warp
import ServerFixtures
    ( bearer
    , getAs
    , getSigned
    , requestWith
    , signIn
    , testAccess
    , withoutSaid
    )
import Test.Hspec (Spec, describe)
import Test.Hspec.QuickCheck (modifyMaxSuccess, prop)
import Test.QuickCheck
    ( Gen
    , Property
    , chooseInt
    , conjoin
    , counterexample
    , forAll
    , ioProperty
    , sublistOf
    , vectorOf
    , (===)
    )

-- | A running server on a fresh database.
withSrv :: (Srv -> IO a) -> IO a
withSrv run = withDb $ \path -> withKels path $ \kels -> do
    mgr <- HC.newManager HC.defaultManagerSettings
    Warp.testWithApplication
        (kelApp <$> testAccess <*> pure kels <*> pure Nothing)
        ( \port ->
            run
                Srv{srvPort = port, srvMgr = mgr, srvStored = lookupMemberKel kels}
        )

-- | Submit an event as a client would: KEL events to @/kel@, actions to @/actions@.
submit :: Srv -> SignedEvent -> IO ()
submit srv se = do
    (st, body) <- case event se of
        Interaction{} ->
            request srv "POST" "/actions" $
                Just (encodingToLazyByteString (encodeSignedEvent se))
        _ -> postKel srv se
    unless (st == 200) $ fail ("setup refused: " <> show body)

-- --------------------------------------------------------
-- Scenario and its expected index
-- --------------------------------------------------------

{- | A team, a generated run after it, and rotations of some
identities after the run, every event submitted in order.
-}
data Scenario = Scenario
    { scTeam :: Team
    , scStart :: World
    -- ^ the team after @a@ removed @b@
    , scSteps :: [Step]
    , scRotations :: [SignedEvent]
    , scLog :: [SignedEvent]
    -- ^ everything submitted, in order
    , scFinal :: World
    }

instance Show Scenario where
    show Scenario{..} =
        "Scenario steps="
            <> show (length scSteps)
            <> " rotations="
            <> show (length scRotations)

genScenario :: Gen Scenario
genScenario = do
    team <- genTeam
    let start = act (tGroup team) (tA team) (IRemove (tB team)) (tWorld team)
    n <- chooseInt (0, 12)
    steps <- genRun n start
    let final = maybe start stAfter (lastMaybe steps)
        submitted = Set.fromList (map (eventPrefix . event) (wLog final))
        hostedIds =
            [c | c <- Map.elems (wIds final), Set.member (chPrefix c) submitted]
    rotating <- sublistOf hostedIds
    rotated <- forM rotating $ \c -> do
        ks <- genKeySet
        pure (rotateChain ks c)
    let rots = map fst rotated
        turned = Map.fromList [(chPrefix c, c) | (_, c) <- rotated]
    pure
        Scenario
            { scTeam = team
            , scStart = start
            , scSteps = steps
            , scRotations = rots
            , scLog = wLog final <> rots
            , scFinal = final{wIds = Map.union turned (wIds final)}
            }

lastMaybe :: [a] -> Maybe a
lastMaybe = foldl' (\_ x -> Just x) Nothing

-- | A group as the scenario sees it: participants and last admitted action.
data Seen = Seen
    { seenPrefixes :: Set Text
    , seenHead :: Text
    }

{- | What each group's index must hold: the team group from its
known composition (founder @a@, adds of @b@, @d@, @e@, app actions
of @b@ and @d@, the removal of @b@ by @a@), then every admitted step: its signer, its add
target, and the event it admitted as the new head.
-}
expectedGroups :: Scenario -> Map Text Seen
expectedGroups Scenario{..} =
    foldl' stepped (Map.singleton tGroup teamSeen) scSteps
  where
    Team{..} = scTeam
    teamSeen =
        Seen
            { seenPrefixes = Set.fromList [tA, tB, tD, tE]
            , seenHead = digestOf (last (wLog scStart))
            }
    stepped acc Step{stOp, stAfter} = case stOp of
        ActOp{opGroup, opSigner, opIntent, opResult = Right ()} ->
            let admitted = digestOf (last (wLog stAfter))
                g = opGroup
                targets = case opIntent of
                    IAdd x -> [x]
                    _ -> []
                seen0 =
                    Map.findWithDefault (Seen Set.empty admitted) g acc
            in  Map.insert
                    g
                    Seen
                        { seenPrefixes =
                            Set.union
                                (seenPrefixes seen0)
                                (Set.fromList (opSigner : targets))
                        , seenHead = admitted
                        }
                    acc
        _ -> acc

-- | Every submitted identity's tip: the digest of its last submitted event.
expectedTips :: Scenario -> Map Text Text
expectedTips Scenario{scLog} =
    Map.fromList [(eventPrefix (event se), digestOf se) | se <- scLog]

{- | The body for a group: the index of D2, and the group as of its
last action. Every member is present on the test clock, so nobody is
silent and no proposal has a deadline.
-}
indexBody :: Map Text Text -> Seen -> World -> Text -> Value
indexBody tips Seen{..} w g =
    object
        [ "head" .= seenHead
        , "kels"
            .= [ object ["prefix" .= pfx, "tip" .= Map.findWithDefault "" pfx tips]
               | pfx <- Set.toAscList seenPrefixes
               ]
        , "members" .= maybe [] members ros
        , "admins" .= maybe [] admins ros
        , "silent" .= ([] :: [Text])
        , "settings" .= genesisConfig
        , "server" .= serverKeyText testKey
        , "proposals" .= map proposal (openOf g w)
        , "time" .= testTime
        , "movedTo" .= Null
        , "waits" .= Null
        , "checkpoint" .= Null
        , "coming" .= ([] :: [Value])
        ]
  where
    ros = roster <$> chainOf g w
    proposal Open{openId, openBy, openChange, openYes} =
        object
            [ "id" .= openId
            , "proposer" .= openBy
            , "mutation" .= mutation openChange
            , "approvals" .= openYes
            , "due" .= Null
            ]
    mutation i = case intentPayload i of
        Object o | Just m <- KeyMap.lookup "mutation" o -> m
        other -> other

digestOf :: SignedEvent -> Text
digestOf = eventDigest . event

getPath :: Srv -> String -> IO (Int, Value)
getPath srv path = request srv "GET" path Nothing

-- | The identity of a prefix, with the keys it has at the end.
identityOf :: Scenario -> Text -> Chain
identityOf sc pfx =
    fromMaybe (error ("unknown identity " <> show pfx)) $
        Map.lookup pfx (wIds (scFinal sc))

-- --------------------------------------------------------
-- Spec
-- --------------------------------------------------------

spec :: Spec
spec = describe "read endpoints" $ do
    describe "INV-41-INDEX/http GET /groups/<gid>" $ modifyMaxSuccess (const 15) $ do
        prop
            "answers each member the head and every signer and add target, former members included, with its current tip"
            indexAnswers
        prop
            "answers an id that is no group as it answers a stranger"
            noSuchGroup
    describe "POST /groups/<gid>/news" $ modifyMaxSuccess (const 15) $ do
        prop
            "answers the index and, of each history, what the member said they have not"
            newsAnswers
        prop
            "answers nobody but members, and only a question it reads"
            newsRefused
    describe "INV-41-AFTER/http GET /kel/<prefix>?after=<sn>" $ modifyMaxSuccess (const 15) $ do
        prop
            "answers exactly the events with s > sn, oldest first; none past the tip"
            afterAnswers
        prop
            "answers the whole KEL without after, other keys ignored"
            wholeAnswers
        prop "answers 400 badQuery for a non-canonical after" badAfter
        prop
            "answers a prefix that is not hosted as any other that is not one's own, 400 badQuery first"
            unhostedAfter

indexAnswers :: Property
indexAnswers = forAll genScenario $ \sc -> ioProperty $ withSrv $ \srv -> do
    mapM_ (submit srv) (scLog sc)
    let groups = expectedGroups sc
        formers =
            [ pfx
            | Step{stOp = ActOp{opIntent = i, opResult = Right ()}} <- scSteps sc
            , pfx <- case i of
                IRemove x -> [x]
                _ -> []
            ]
    answers <- forM (Map.toList groups) $ \(g, seen) -> do
        let readers = maybe [] (members . roster) (chainOf g (scFinal sc))
        forM readers $ \m -> do
            r <-
                getSigned srv (identityOf sc m) ("/groups/" <> T.unpack g)
            pure $
                counterexample ("group " <> T.unpack g <> " read by " <> T.unpack m) $
                    fmap withoutSaid r
                        === (200, indexBody (expectedTips sc) seen (scFinal sc) g)
    pure $
        counterexample ("removed members: " <> show formers) $
            conjoin (concat answers)

noSuchGroup :: Property
noSuchGroup = forAll genScenario $ \sc -> ioProperty $ withSrv $ \srv -> do
    mapM_ (submit srv) (scLog sc)
    -- a member's inception and a rotation are hosted digests, never a group id
    let notGroups =
            [ digestOf se
            | se@SignedEvent{event = Inception{}} <- scLog sc
            , isNothing (chainOf (digestOf se) (scFinal sc))
            ]
                <> ["Enot-a-digest"]
    s <- signIn srv (identityOf sc (tA (scTeam sc)))
    rs <- forM notGroups $ \g -> getAs srv s ("/groups/" <> T.unpack g)
    pure $ conjoin [refused 403 "notAMember" r | r <- rs]

-- | A scenario's identities with their submitted events, oldest first.
kelsOf :: Scenario -> Map Text [SignedEvent]
kelsOf sc =
    Map.fromListWith
        (flip (<>))
        [(eventPrefix (event se), [se]) | se <- scLog sc]

newsAnswers :: Property
newsAnswers = forAll scenario $ \(sc, spare) -> ioProperty $ withSrv $ \srv -> do
    mapM_ (submit srv) (scLog sc)
    checks <- forM (Map.keys (expectedGroups sc)) $ \g -> do
        let readers = maybe [] (members . roster) (chainOf g (scFinal sc))
            path = "/groups/" <> T.unpack g
        forM (zip [0 ..] readers) $ \(n, m) -> do
            s <- signIn srv (identityOf sc m)
            index <- getAs srv s path
            let inIt = Map.restrictKeys (kelsOf sc) (Set.fromList (inIndex (snd index)))
                -- of some they have nothing, of some all, of some a part, and
                -- of some more than there is
                have =
                    Map.mapMaybe id . Map.fromList $
                        [ (pfx, if k == 0 then Nothing else Just (k - 1))
                        | ((pfx, _), k) <- zip (Map.toList inIt) (drop n (cycle spare))
                        ]
                new =
                    Map.filter (not . null) $
                        Map.mapWithKey
                            (\pfx -> drop (maybe 0 (+ 1) (Map.lookup pfx have)))
                            inIt
            (status, body) <- askNews srv s g (object ["have" .= have])
            pure $
                conjoin
                    [ (status, fmap (Map.map (map digestOf)) (newsIn body))
                        === (200, Right (Map.map (map digestOf) new))
                    , withoutSaid (without "news" body)
                        === withoutSaid (snd index)
                    ]
    pure $ conjoin (concat checks)
  where
    scenario = (,) <$> genScenario <*> vectorOf 7 (chooseInt (0, 6))
    inIndex = \case
        Object o
            | Just (Array kels) <- KeyMap.lookup "kels" o ->
                [ p
                | Object k <- toList kels
                , Just (String p) <- [KeyMap.lookup "prefix" k]
                ]
        _ -> []
    newsIn = \case
        Object o
            | Just (Object news) <- KeyMap.lookup "news" o ->
                traverse fetched (KeyMap.toMapText news)
        other -> Left (show other)
    without k = \case
        Object o -> Object (KeyMap.delete k o)
        v -> v

askNews :: Srv -> Text -> Text -> Value -> IO (Int, Value)
askNews srv s g =
    requestWith
        srv
        [bearer s]
        "POST"
        ("/groups/" <> T.unpack g <> "/news")
        . Just
        . encode

newsRefused :: Property
newsRefused =
    forAll ((,) <$> genScenario <*> genMember) $ \(sc, fresh) ->
        ioProperty $ withSrv $ \srv -> do
            mapM_ (submit srv) (scLog sc)
            mapM_ (postKel srv) (chEvents fresh)
            stranger <- signIn srv fresh
            checks <- forM (Map.keys (expectedGroups sc)) $ \g -> do
                let all' = object ["have" .= object []]
                r <- askNews srv stranger g all'
                nobody <-
                    request srv "POST" ("/groups/" <> T.unpack g <> "/news") $
                        Just (encode all')
                bad <-
                    forM
                        [ object []
                        , object ["have" .= object ["x" .= (-1 :: Int)]]
                        , object ["have" .= object ["x" .= (0.5 :: Double)]]
                        , object ["have" .= object [], "more" .= True]
                        ]
                        (askNews srv stranger g)
                pure $
                    conjoin $
                        refused 403 "notAMember" r
                            : refused 401 "notSignedIn" nobody
                            : map (refused 400 "notDecodable") bad
            pure $ conjoin checks

afterAnswers :: Property
afterAnswers = forAll genScenario $ \sc -> ioProperty $ withSrv $ \srv -> do
    mapM_ (submit srv) (scLog sc)
    checks <- forM (Map.toList (kelsOf sc)) $ \(pfx, ses) -> do
        s <- signIn srv (identityOf sc pfx)
        forM [0 .. length ses + 1] $ \sn -> do
            (st, body) <-
                getAs srv s ("/kel/" <> T.unpack pfx <> "?after=" <> show sn)
            pure $
                counterexample (T.unpack pfx <> " after " <> show sn) $
                    (st, fmap (map digestOf) (fetched body))
                        === (200, Right (map digestOf (drop (sn + 1) ses)))
    pure $ conjoin (concat checks)

wholeAnswers :: Property
wholeAnswers = forAll genScenario $ \sc -> ioProperty $ withSrv $ \srv -> do
    mapM_ (submit srv) (scLog sc)
    checks <- forM (Map.toList (kelsOf sc)) $ \(pfx, ses) -> do
        let whole = Right (map digestOf ses)
            path = "/kel/" <> T.unpack pfx
        s <- signIn srv (identityOf sc pfx)
        let answered = fmap (fmap (fmap (map digestOf) . fetched))
        rs <-
            forM [path, path <> "?other=1", path <> "?other=1&after=0"] $
                answered . getAs srv s
        pure $
            counterexample (T.unpack pfx) $
                rs
                    === [ (200, whole)
                        , (200, whole)
                        , (200, Right (map digestOf (drop 1 ses)))
                        ]
    pure $ conjoin checks

badAfter :: Property
badAfter = forAll genScenario $ \sc -> ioProperty $ withSrv $ \srv -> do
    mapM_ (submit srv) (scLog sc)
    let bad =
            [ "?after=-1"
            , "?after=01"
            , "?after=%2B1"
            , "?after=1.0"
            , "?after=%201"
            , "?after=0x1"
            , "?after=a"
            , "?after="
            , "?after"
            , "?after=99999999999999999999999"
            ]
    checks <- forM (Map.keys (kelsOf sc)) $ \pfx ->
        forM bad $ \q -> do
            r <- getPath srv ("/kel/" <> T.unpack pfx <> q)
            pure $ counterexample q $ refused 400 "badQuery" r
    pure $ conjoin (concat checks)

unhostedAfter :: Property
unhostedAfter =
    forAll ((,) <$> genScenario <*> genMember) $ \(sc, fresh) ->
        ioProperty $ withSrv $ \srv -> do
            mapM_ (submit srv) (scLog sc)
            s <- signIn srv (identityOf sc (tA (scTeam sc)))
            let hosted = Map.keysSet (kelsOf sc)
                unhosted =
                    chPrefix fresh
                        : [ pfx
                          | pfx <- Map.keys (wIds (scFinal sc))
                          , not (Set.member pfx hosted)
                          ]
            checks <- forM unhosted $ \pfx -> do
                let path = "/kel/" <> T.unpack pfx
                found <- forM ["", "?after=0"] $ \q -> do
                    r <- getAs srv s (path <> q)
                    pure $
                        counterexample (path <> q) $
                            refused 403 "notYourHistory" r
                badQ <- getPath srv (path <> "?after=01")
                pure $
                    found
                        <> [ counterexample (path <> "?after=01") $
                                refused 400 "badQuery" badQ
                           ]
            pure $ conjoin (concat checks)
