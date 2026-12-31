{-# LANGUAGE RecordWildCards #-}

{- |
Module      : NewerKindSpec
Description : A history with a kind of key this program does not know
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

A key, a promised key or a server's key that is written as CESR writes
one, with a code this program does not know, was made by a newer
program. What this program can check of the history that holds it is
checked first; only when all of that holds is it refused as newer.
-}
module NewerKindSpec (spec) where

import Control.Exception (IOException, try)
import Data.Aeson (Value (..), object, (.=))
import Data.Aeson.Encoding (encodingToLazyByteString)
import Data.Aeson.KeyMap qualified as KM
import Data.List (isInfixOf)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Data.Text.Lazy qualified as LT
import Data.Text.Lazy.Encoding qualified as LTE
import Database.SQLite.Simple (execute, withConnection)
import KelGroups.Copy
    ( Copy (..)
    , How (..)
    , StartRefusal (..)
    , encodeCopy
    , startGroup
    )
import KelGroups.Group
    ( GroupRefusal (..)
    , Hosted (..)
    , admit
    , decodeAction
    )
import KelGroups.Kel
    ( KelRefusal (..)
    , appendInteraction
    , host
    , rotate
    )
import KelGroups.Kel.Codec
    ( encodeSignatures
    , encodeSignedEvent
    )
import KelGroups.ServerKey (noServerKey)
import Keri.Cesr.DerivationCode (DerivationCode (..))
import Keri.Cesr.Encode qualified as Cesr
import Keri.Cesr.Primitive (Primitive (..))
import Keri.Crypto.Blake3 qualified as Blake3
import Keri.Event
    ( Event (..)
    , InceptionData (..)
    , InteractionData (..)
    , RotationData (..)
    , eventDigest
    , eventPrefix
    , eventSequenceNumber
    )
import Keri.Event.Serialize (serializeEvent)
import Keri.Kel (SignedEvent (..))
import MemberKelFixtures
    ( KeySet (..)
    , genKeySetSized
    , inceptionOf
    , interactionOf
    , mapInception
    , mapInteraction
    , mapRotation
    , resaid
    , rotationOf
    , signAll
    )
import MemberKelStoreSpec (withDb, withKels)
import ServerFixtures (request, withServer)
import Test.Hspec
    ( Spec
    , describe
    , expectationFailure
    , it
    , shouldBe
    , shouldSatisfy
    )
import Test.QuickCheck (generate)

-- | As CESR writes a secp256k1 public key, which this program does not know.
newerKey :: Text
newerKey = "1AAB" <> T.replicate 44 "A"

-- | As CESR writes a secp256k1 signature.
newerSignature :: Text
newerSignature = "0C" <> T.replicate 86 "A"

-- | As CESR writes a BLAKE3 digest: the promise of a key in another way.
newerDigest :: Text
newerDigest = "E" <> T.replicate 43 "A"

-- | What each history is made of: an honest founder and their next keys.
data World = World
    { current :: KeySet
    , next :: KeySet
    , later :: KeySet
    , stranger :: KeySet
    -- ^ Keys that nobody promised
    }

world :: IO World
world =
    World
        <$> generate (one <$> genKeySetSized 1)
        <*> generate (one <$> genKeySetSized 1)
        <*> generate (one <$> genKeySetSized 1)
        <*> generate (one <$> genKeySetSized 1)
  where
    one ks = ks{ksThreshold = 1}

honest :: World -> SignedEvent
honest World{..} = signAll (ksPairs current) (inceptionOf current next)

-- | The honest inception with one change, its SAID and signature made again.
inceptionWith
    :: (InceptionData -> InceptionData) -> World -> SignedEvent
inceptionWith f World{..} =
    signAll (ksPairs current) . resaid . mapInception f $
        inceptionOf current next

-- | The honest rotation with one change, signed by the revealed key.
rotationWith
    :: (RotationData -> RotationData) -> World -> SignedEvent
rotationWith f w@World{..} =
    let first = event (honest w)
    in  signAll (ksPairs next) . resaid . mapRotation f $
            rotationOf
                (eventPrefix first)
                1
                (eventDigest first)
                next
                later

interactionWith :: [Value] -> World -> SignedEvent
interactionWith held w@World{..} =
    let first = event (honest w)
    in  signAll (ksPairs current) . resaid $
            mapInteraction
                (\InteractionData{..} -> InteractionData{anchors = held, ..})
                (interactionOf (eventPrefix first) 1 (eventDigest first))

-- | One signature more, at a place of its own, written in a newer way.
alsoSigned :: Text -> SignedEvent -> SignedEvent
alsoSigned s se = se{signatures = signatures se <> [(1, s)]}

-- | The promise of a key: the digest of its text, whatever its kind.
promiseOf :: Text -> Text
promiseOf k =
    Cesr.encode
        Primitive{code = Blake2bDigest, raw = Blake3.hash (TE.encodeUtf8 k)}

-- | Signed at the first place, which holds a key this program cannot read.
unreadably :: Event -> SignedEvent
unreadably e = SignedEvent{event = e, signatures = [(0, newerSignature)]}

{- | A founder who promised a key of a newer kind, and the change of key
that reveals this one
-}
revealing :: Text -> World -> [SignedEvent]
revealing k w@World{..} =
    let first =
            inceptionWith
                ( \InceptionData{..} ->
                    InceptionData{nextKeys = [promiseOf newerKey], ..}
                )
                w
        change =
            resaid
                . mapRotation (\RotationData{..} -> RotationData{keys = [k], ..})
                $ rotationOf
                    (eventPrefix (event first))
                    1
                    (eventDigest (event first))
                    next
                    later
    in  [first, unreadably change]

-- | The three places a group's history names the key of a server.
namingServer :: Text -> [(String, Value)]
namingServer k =
    [ ("a founding", payload ["t" .= s "genesis", "server" .= k])
    ,
        ( "a move"
        , mutation ["t" .= s "move", "to" .= s "new.example", "key" .= k]
        )
    , ("a new key of the server", mutation ["t" .= s "accept", "key" .= k])
    ]
  where
    s = id :: Text -> Text
    payload fields = object ["payload" .= object fields]
    mutation fields =
        payload ["t" .= s "propose", "mutation" .= object fields]

{- | Every history of one identity that holds something of a newer kind
and nothing wrong that this program could see.
-}
histories :: World -> [(String, [SignedEvent])]
histories w =
    [ ("a key at the start", [withNewerKey w])
    ,
        ( "a promised key at the start"
        ,
            [ inceptionWith
                ( \InceptionData{..} ->
                    InceptionData{nextKeys = nextKeys <> [newerDigest], ..}
                )
                w
            ]
        )
    , ("a promised key, revealed", revealing newerKey w)
    ,
        ( "a promised key at a change of key"
        ,
            [ honest w
            , rotationWith
                ( \RotationData{..} ->
                    RotationData{nextKeys = nextKeys <> [newerDigest], ..}
                )
                w
            ]
        )
    ]
        <> [ ( "the server's key in " <> what
             , [honest w, interactionWith [anchor] w]
             )
           | (what, anchor) <- namingServer newerKey
           ]

withNewerKey :: World -> SignedEvent
withNewerKey =
    inceptionWith
        (\InceptionData{..} -> InceptionData{keys = keys <> [newerKey], ..})

{- | Histories with something wrong that this program can see, though they
hold something of a newer kind too, or look as if they did.
-}
wrongs :: World -> [(String, [SignedEvent], KelRefusal)]
wrongs w@World{..} =
    [
        ( "an amount altered, signed with a known code"
        , [honest w, altered knownSignature]
        , InvalidSignatures
        )
    ,
        ( "an amount altered, signed with an unknown code"
        , [honest w, altered newerSignature]
        , InvalidSignatures
        )
    ,
        ( "a change of key to a stranger's key"
        , [honest w, toStranger]
        , CommitmentNotRevealed
        )
    ,
        ( "the same, with one more signature of an unknown code"
        , [honest w, alsoSigned newerSignature toStranger]
        , CommitmentNotRevealed
        )
    ,
        ( "one letter of the last signature changed"
        , [honest w, spoiled (paid 10)]
        , InvalidSignatures
        )
    ,
        ( "a stranger's key of a newer kind, never promised"
        , revealing ("1AAB" <> T.replicate 44 "B") w
        , CommitmentNotRevealed
        )
    ,
        ( "one signature more at the start"
        , [alsoSigned newerSignature (honest w)]
        , InvalidSignatures
        )
    ,
        ( "one signature more on a change of key"
        , [honest w, alsoSigned newerSignature (rotationWith id w)]
        , InvalidSignatures
        )
    ,
        ( "one signature more on an action"
        , [honest w, alsoSigned newerSignature (paid 10)]
        , InvalidSignatures
        )
    ,
        ( "a wrong signature beside a key of a newer kind"
        , [(withNewerKey w){signatures = [(0, knownSignature)]}]
        , InvalidSignatures
        )
    ,
        ( "no signature beside a key of a newer kind"
        , [(withNewerKey w){signatures = []}]
        , InvalidSignatures
        )
    ,
        ( "a wrong signature of an action naming a newer server's key"
        ,
            [ honest w
            , (interactionWith (snd <$> take 1 (namingServer newerKey)) w)
                { signatures = [(0, knownSignature)]
                }
            ]
        , InvalidSignatures
        )
    ]
  where
    knownSignature = "0B" <> T.replicate 86 "A"
    amount n = object ["paid" .= (n :: Int)]
    paid n = interactionWith [amount n] w
    altered sig =
        SignedEvent
            { event = event (paid 1000)
            , signatures = [(0, sig)]
            }
    toStranger =
        let first = event (honest w)
        in  signAll (ksPairs stranger) $
                rotationOf
                    (eventPrefix first)
                    1
                    (eventDigest first)
                    stranger
                    later
    spoiled se =
        se
            { signatures =
                [(i, T.cons '1' (T.drop 1 t)) | (i, t) <- signatures se]
            }

{- | A newer program that brings a new kind of key may write what stands
beside it in another way too.
-}
besides :: World -> [(String, [SignedEvent])]
besides w =
    [ ("no ML-KEM key at the start", [newerWith (KM.delete "quantum") w])
    ,
        ( "something more at the start"
        , [newerWith (KM.insert "more" (Bool True)) w]
        )
    ,
        ( "something more beside a new promise"
        ,
            [ honest w
            , rotationWith
                ( \RotationData{..} ->
                    RotationData
                        { nextKeys = nextKeys <> [newerDigest]
                        , anchors = anchors <> [object ["more" .= True]]
                        , ..
                        }
                )
                w
            ]
        )
    ,
        ( "an action naming a newer server's key, written in a newer way"
        ,
            [ honest w
            , interactionWith
                ((snd <$> take 1 (namingServer newerKey)) <> [Number 1.5])
                w
            ]
        )
    ]

-- | A newer key at the start, and the anchors beside it changed.
newerWith
    :: (KM.KeyMap Value -> KM.KeyMap Value) -> World -> SignedEvent
newerWith f =
    inceptionWith
        ( \InceptionData{..} ->
            InceptionData
                { keys = keys <> [newerKey]
                , anchors = map beside anchors
                , ..
                }
        )
  where
    beside = \case
        Object o -> Object (f o)
        v -> v

-- | The rule of a history, event by event.
judged :: [SignedEvent] -> Either KelRefusal ()
judged [] = Left Unhosted
judged (first : rest) = host first >>= go rest
  where
    go [] _ = Right ()
    go (se : more) kel = case event se of
        Rotation{} -> rotate kel se >>= go more
        _ -> appendInteraction kel se >>= go more

wronglySigned :: World -> SignedEvent
wronglySigned w =
    (honest w){signatures = [(0, "0B" <> T.replicate 86 "A")]}

{- | Two founders, the first one's history of a newer kind sorting before the
second's, so that a store reads it first.
-}
newerThenFaulty :: IO (World, World)
newerThenFaulty = do
    a <- world
    b <- world
    if eventPrefix (event (withNewerKey a)) < eventPrefix (event (honest b))
        then pure (a, b)
        else newerThenFaulty

-- | A row written into a store, whatever the rule would say of it.
stored :: FilePath -> SignedEvent -> IO ()
stored path SignedEvent{event = e, signatures} =
    withConnection path $ \conn ->
        execute
            conn
            "INSERT INTO member_kel_events \
            \(prefix, sn, event_bytes, signatures, digest) \
            \VALUES (?, ?, ?, ?, ?)"
            ( eventPrefix e
            , eventSequenceNumber e
            , TE.decodeUtf8 (serializeEvent e)
            , LT.toStrict . LTE.decodeUtf8 . encodingToLazyByteString $
                encodeSignatures signatures
            , eventDigest e
            )

reason :: Text
reason =
    "holds a kind of key this program does not know, so it cannot say \
    \whether it is right; a newer version may"

errorAndDetail :: Value -> (Maybe Value, Maybe Value)
errorAndDetail = \case
    Object o -> (KM.lookup "error" o, KM.lookup "detail" o)
    _ -> (Nothing, Nothing)

spec :: Spec
spec = describe "a kind of key this program does not know" $ do
    it "is refused as that, wherever it stands in a history" $ do
        w <- world
        [(what, judged ses) | (what, ses) <- histories w]
            `shouldBe` [(what, Left NewerKind) | (what, _) <- histories w]

    it "is refused as that when an action naming it is read" $ do
        w <- world
        let read_ anchor =
                either Just (const Nothing) $
                    decodeAction (interactionWith [anchor] w)
        [(what, read_ anchor) | (what, anchor) <- namingServer newerKey]
            `shouldBe` [ (what, Just (KelRefused NewerKind))
                       | (what, _) <- namingServer newerKey
                       ]

    it "is said too when what stands beside the key is new" $ do
        w <- world
        [(what, judged ses) | (what, ses) <- besides w]
            `shouldBe` [(what, Left NewerKind) | (what, _) <- besides w]
        let unsigned =
                (newerWith (KM.delete "quantum") w)
                    { signatures = [(0, "0B" <> T.replicate 86 "A")]
                    }
        judged [unsigned] `shouldBe` Left InvalidSignatures

    it "is not said of a copy that holds a fault in another history" $ do
        (newer, faulty) <- newerThenFaulty
        let gid = eventPrefix (event (honest newer))
            started kels =
                either Just (const Nothing) $
                    startGroup
                        noServerKey
                        0
                        Nothing
                        Continue
                        (Hosted Map.empty Map.empty Map.empty Map.empty Set.empty)
                        (Copy gid Nothing kels)
            unreadable = [withNewerKey newer]
        map
            started
            [ [unreadable, [wronglySigned faulty]]
            , [[wronglySigned faulty], unreadable]
            ]
            `shouldBe` replicate 2 (Just (BadHistory InvalidSignatures))

    it "is not said of a store that holds a fault in another history" $ do
        (newer, faulty) <- newerThenFaulty
        withDb $ \path -> do
            withKels path (const (pure ()))
            stored path (withNewerKey newer)
            stored path (wronglySigned faulty)
            opened <- try (withKels path (const (pure ())))
            case opened of
                Left err ->
                    show (err :: IOException)
                        `shouldSatisfy` ("InvalidSignatures" `isInfixOf`)
                Right () -> expectationFailure "the store opened"

    it "is not said where something can be seen to be wrong" $ do
        w <- world
        [(what, judged ses) | (what, ses, _) <- wrongs w]
            `shouldBe` [(what, Left why) | (what, _, why) <- wrongs w]

    it "is said of a submission only when the rest of it holds" $ do
        w <- world
        let kel = either (error . show) id (host (honest w))
            hosted =
                Hosted
                    (Map.singleton (eventPrefix (event (honest w))) kel)
                    Map.empty
                    Map.empty
                    Map.empty
                    Set.empty
            answered se = either Just (const Nothing) (admit noServerKey 0 hosted se)
            sound = interactionWith (snd <$> take 1 (namingServer newerKey)) w
            redigested =
                sound
                    { event =
                        mapInteraction
                            (\InteractionData{..} -> InteractionData{sequenceNumber = 2, ..})
                            (event sound)
                    }
            missigned =
                sound{signatures = [(0, "0B" <> T.replicate 86 "A")]}
        map answered [sound, redigested, missigned]
            `shouldBe` map
                (Just . KelRefused)
                [NewerKind, SaidMismatch, InvalidSignatures]

    it "is not said of a history that was altered" $ do
        w <- world
        let se =
                inceptionWith
                    (\InceptionData{..} -> InceptionData{keys = keys <> [newerKey], ..})
                    w
            altered =
                se
                    { event =
                        mapInception
                            (\InceptionData{..} -> InceptionData{signingThreshold = 2, ..})
                            (event se)
                    }
        judged [altered] `shouldBe` Left SaidMismatch

    it "refuses a copy of a group for that reason" $ do
        w <- world
        let gid = eventPrefix (event (honest w))
            started ses =
                either Just (const Nothing) $
                    startGroup
                        noServerKey
                        0
                        Nothing
                        Continue
                        (Hosted Map.empty Map.empty Map.empty Map.empty Set.empty)
                        (Copy gid Nothing [ses])
        [(what, started ses) | (what, ses) <- histories w]
            `shouldBe` [ (what, Just (BadHistory NewerKind))
                       | (what, _) <- histories w
                       ]

    it "is answered by the server with a name and words of its own" $ do
        w <- world
        withServer $ \srv -> do
            let posted path body = do
                    (status, answer) <-
                        request srv "POST" path (Just (encodingToLazyByteString body))
                    pure (status, errorAndDetail answer)
                refused =
                    (422, (Just (String "newerKind"), Just (String reason)))
                ses = [withNewerKey w]
            r <- posted "/kel" $ encodeSignedEvent (withNewerKey w)
            r `shouldBe` refused
            copy <-
                posted "/groups" $
                    encodeCopy (Copy (eventPrefix (event (honest w))) Nothing [ses])
            copy `shouldBe` refused

    it "keeps a store that holds it from opening, and says why" $ do
        w <- world
        withDb $ \path -> do
            withKels path (const (pure ()))
            stored path (withNewerKey w)
            opened <- try (withKels path (const (pure ())))
            case opened of
                Left err ->
                    show (err :: IOException)
                        `shouldSatisfy` (T.unpack reason `isInfixOf`)
                Right () -> expectationFailure "the store opened"
