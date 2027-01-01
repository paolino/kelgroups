{- |
Module      : GroupFixtures
Description : Legitimately signed group actions for tests
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

Group anchors written literally in the wire form of data model
D1, carried by interaction events built with keri-hs and signed
by the current keys of a member KEL fixture.
-}
module GroupFixtures
    ( -- * Anchors (data model D1)
      testTime
    , admitNow
    , testSigner
    , testKey
    , otherKey
    , openTestKels
    , openCheckedKels
    , closeTestKels
    , withTestKey
    , genesisPayload
    , genesisAnchor
    , genesisConfig
    , approvePayload
    , actionAnchor
    , appAnchor
    , appPayload
    , memberPayload
    , leavePayload
    , genAppData
    , genNumericData
    , respellNumbers

      -- * Actions
    , anchoredOf
    , actWith
    , genesisOf
    , groupOf
    , appOf
    , genMember
    , genMemberOf
    , genMultiKeyMember
    ) where

import Data.Aeson (FromJSON, ToJSON, Value (..), object, (.=))
import Data.ByteString qualified as BS
import Data.Scientific (base10Exponent, coefficient, scientific)
import Data.Text (Text)
import Data.Text qualified as T
import KelGroups.App (AppRules, noApp)
import KelGroups.Group
    ( Admission
    , Admitted (..)
    , GroupRefusal
    , Hosted
    , admit
    )
import KelGroups.Kel.Store
    ( MemberKels
    , Opening (..)
    , closeMemberKels
    , keptWrongly
    , openMemberKelsWith
    , publicWaiting
    )
import KelGroups.ServerKey
    ( ServerKey
    , ServerSigner
    , serverKeyText
    , signerFrom
    , signerKey
    )
import Keri.Event (Event, eventDigest, eventPrefix)
import Keri.Event.Interaction
    ( InteractionConfig (..)
    , mkInteraction
    )
import Keri.Kel (SignedEvent (..))
import MemberKelFixtures
    ( Chain (..)
    , KeySet (..)
    , genKeyPair
    , genRotChain
    , genRotFrom
    , rotateChain
    , signAll
    , startChain
    , startIn
    )
import Test.Hspec (shouldReturn)
import Test.QuickCheck (Gen, chooseInt, elements, oneof, vectorOf)

-- | The clock of every test server and the time of every anchor.
testTime :: Integer
testTime = 1000

{- | Settings under which nobody goes silent while a test runs: the
membership specs are about who may do what, not about time.
-}
genesisConfig :: Value
genesisConfig =
    object
        [ "silence" .= (1000000000 :: Int)
        , "wait" .= (600 :: Int)
        , "threshold"
            .= object
                [ "t" .= ("moreThan" :: Text)
                , "num" .= (1 :: Int)
                , "den" .= (2 :: Int)
                ]
        ]

-- | What every test server signs with.
testSigner :: ServerSigner
testSigner = either error id (signerFrom (BS.replicate 32 7))

testKey :: ServerKey
testKey = signerKey testSigner

-- | The key of a server that is none of these.
otherKey :: ServerKey
otherKey =
    signerKey (either error id (signerFrom (BS.replicate 32 8)))

-- | A store as 'openMemberKels' opens it, that signs with the test key.
openTestKels
    :: (ToJSON s, FromJSON s)
    => AppRules s -> IO Integer -> FilePath -> IO (MemberKels s)
openTestKels = openMemberKelsWith (pure testSigner) publicWaiting (GoingOn "test")

-- | The same, that checks every history again.
openCheckedKels
    :: (ToJSON s, FromJSON s)
    => AppRules s -> IO Integer -> FilePath -> IO (MemberKels s)
openCheckedKels =
    openMemberKelsWith (pure testSigner) publicWaiting (Checking "test")

{- | Close a store, once all that it keeps beside the histories was found to be
what follows from them.
-}
closeTestKels :: MemberKels s -> IO ()
closeTestKels kels = do
    keptWrongly kels `shouldReturn` []
    closeMemberKels kels

{- | Give the file of a server that is not started yet the test key, which it
then keeps.
-}
withTestKey :: FilePath -> IO ()
withTestKey path = openTestKels noApp (pure 0) path >>= closeTestKels

-- | @{"t": "genesis", "config": c, "server": k}@, for the test servers.
genesisPayload :: Value
genesisPayload =
    object
        [ "t" .= ("genesis" :: Text)
        , "config" .= genesisConfig
        , "server" .= serverKeyText testKey
        ]

-- | The anchor of a genesis.
genesisAnchor :: Value
genesisAnchor =
    object ["payload" .= genesisPayload, "time" .= testTime]

-- | @{"t": "approve", "proposal": i}@.
approvePayload :: Text -> Value
approvePayload i =
    object ["t" .= ("approve" :: Text), "proposal" .= i]

-- | Admit at the test clock: the state and the answer.
admitNow
    :: Hosted
    -> SignedEvent
    -> Either GroupRefusal (Hosted, Admission)
admitNow h se =
    (\a -> (admittedState a, admission a)) <$> admit testKey testTime h se

-- | @{"t": "app", "data": d}@.
appPayload :: Value -> Value
appPayload d = object ["t" .= ("app" :: Text), "data" .= d]

{- | An @add@ of @x@, or the proposal of a @remove@, @grant@ or
@revoke@ of @x@.
-}
memberPayload :: Text -> Text -> Value
memberPayload t x
    | t == "add" = member
    | otherwise =
        object ["t" .= ("propose" :: Text), "mutation" .= member]
  where
    member = object ["t" .= t, "member" .= x]

-- | @{"t": "leave"}@.
leavePayload :: Value
leavePayload = object ["t" .= ("leave" :: Text)]

-- | @{"group": g, "prev": h, "payload": pl, "time": t}@.
actionAnchor :: Text -> Text -> Value -> Value
actionAnchor g h pl =
    object
        ["group" .= g, "prev" .= h, "payload" .= pl, "time" .= testTime]

-- | @{"group": g, "prev": h, "payload": {"t": "app", "data": d}}@.
appAnchor :: Text -> Text -> Value -> Value
appAnchor g h d = actionAnchor g h (appPayload d)

-- | Small application data.
genAppData :: Gen Value
genAppData =
    oneof
        [ String . T.pack . show <$> chooseInt (0, 1000000)
        , Number . fromIntegral <$> chooseInt (-1000, 1000)
        , (\n -> object ["n" .= n]) <$> chooseInt (0, 1000)
        ]

{- | Application data holding numbers, nested in an object and an
array, so it has spellings that are equal values with other bytes.
-}
genNumericData :: Gen Value
genNumericData = do
    n <- chooseInt (-1000, 1000)
    ns <- vectorOf 2 (chooseInt (0, 1000))
    pure $ object ["n" .= n, "ns" .= ns]

{- | Spell every number with @k@ more trailing zero decimals:
@1@ becomes @1.0@ for @k = 1@. The value is equal (Eq on
@Value@ compares numbers by value); its serialization is not.
-}
respellNumbers :: Int -> Value -> Value
respellNumbers k = \case
    Number s ->
        Number $
            scientific
                (coefficient s * 10 ^ k)
                (base10Exponent s - k)
    Object o -> Object (fmap (respellNumbers k) o)
    Array xs -> Array (fmap (respellNumbers k) xs)
    other -> other

-- | An interaction with these anchors.
anchoredOf :: Text -> Int -> Text -> [Value] -> Event
anchoredOf pfx sn prior as =
    mkInteraction
        InteractionConfig
            { ixPrefix = pfx
            , ixSequenceNumber = sn
            , ixPriorDigest = prior
            , ixAnchors = as
            }

-- | Interact with these anchors, signed by the current keys.
actWith :: [Value] -> Chain -> (SignedEvent, Chain)
actWith as ch =
    let evt = anchoredOf (chPrefix ch) (chSn ch + 1) (chTip ch) as
        se = signAll (ksPairs (chCurrent ch)) evt
    in  ( se
        , ch
            { chEvents = chEvents ch <> [se]
            , chSn = chSn ch + 1
            , chTip = eventDigest evt
            }
        )

-- | A genesis action; its group id is the signer's identifier.
genesisOf :: Chain -> (SignedEvent, Chain)
genesisOf = actWith [genesisAnchor]

-- | The group a genesis founds: its signer's identifier.
groupOf :: SignedEvent -> Text
groupOf = eventPrefix . event

-- | An app action in group @g@ extending head @h@.
appOf :: Text -> Text -> Value -> Chain -> (SignedEvent, Chain)
appOf g h d = actWith [appAnchor g h d]

-- | A founder's KEL: an inception and zero to four rotations.
genMember :: Gen Chain
genMember = genRotChain

-- | The same, of an identity made for this group.
genMemberOf :: Text -> Gen Chain
genMemberOf = genRotFrom . startIn

{- | A member KEL whose every key set has two or three keys and a
threshold below their number, so the first @threshold@ keys and
all keys are two distinct signature sets meeting it.
-}
genMultiKeyMember :: Gen Chain
genMultiKeyMember = do
    ks0 <- genSubThreshold
    ks1 <- genSubThreshold
    rotations <- chooseInt (0, 2)
    nexts <- mapM (const genSubThreshold) [1 .. rotations]
    pure $
        foldl (\ch ks -> snd (rotateChain ks ch)) (startChain ks0 ks1) nexts
  where
    genSubThreshold = do
        n <- elements [2, 3]
        kps <- vectorOf n genKeyPair
        kt <- chooseInt (1, n - 1)
        pure KeySet{ksPairs = kps, ksThreshold = kt}
