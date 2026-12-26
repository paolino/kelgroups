{-# LANGUAGE RecordWildCards #-}

{- |
Module      : NewerKindSpec
Description : A history with a kind of key this program does not know
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

A key, a promised key or a signature that is written as CESR writes
one, with a code this program does not know, was made by a newer
program. The history that holds it is refused for that and for
nothing else: it is not said to be altered, and it is not read as
something else.
-}
module NewerKindSpec (spec) where

import Control.Exception (IOException, try)
import Data.Aeson (Value (..), object, (.=))
import Data.Aeson.Encoding (encodingToLazyByteString)
import Data.Aeson.KeyMap qualified as KM
import Data.List (isInfixOf)
import Data.Map.Strict qualified as Map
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
    }

world :: IO World
world =
    World
        <$> generate (one <$> genKeySetSized 1)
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

-- | One signature more, at this place, made in a newer way.
alsoSigned :: Text -> SignedEvent -> SignedEvent
alsoSigned s se = se{signatures = signatures se <> [(1, s)]}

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

-- | Every history of one identity that holds something of a newer kind.
histories :: World -> [(String, [SignedEvent])]
histories w =
    [
        ( "a key at the start"
        ,
            [ inceptionWith
                (\InceptionData{..} -> InceptionData{keys = keys <> [newerKey], ..})
                w
            ]
        )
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
    , ("a signature at the start", [alsoSigned newerSignature (honest w)])
    ,
        ( "a revealed key"
        ,
            [ honest w
            , rotationWith
                (\RotationData{..} -> RotationData{keys = keys <> [newerKey], ..})
                w
            ]
        )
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
    ,
        ( "a signature of a change of key"
        ,
            [ honest w
            , alsoSigned newerSignature (rotationWith id w)
            ]
        )
    ,
        ( "a signature of an action"
        , [honest w, alsoSigned newerSignature (interactionWith [] w)]
        )
    ]
        <> [ ( "the server's key in " <> what
             , [honest w, interactionWith [anchor] w]
             )
           | (what, anchor) <- namingServer newerKey
           ]

-- | The rule of a history, event by event.
judged :: [SignedEvent] -> Either KelRefusal ()
judged [] = Left Unhosted
judged (first : rest) = host first >>= go rest
  where
    go [] _ = Right ()
    go (se : more) kel = case event se of
        Rotation{} -> rotate kel se >>= go more
        _ -> appendInteraction kel se >>= go more

reason :: Text
reason = "made with a newer kind of key"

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

    it "is not what a wrong signature of a known kind is" $ do
        w <- world
        let known = "0B" <> T.replicate 86 "A"
            noKindAtAll = "0CAAA"
        map
            (judged . pure . (`alsoSigned` honest w))
            [known, noKindAtAll]
            `shouldBe` [Left InvalidSignatures, Left InvalidSignatures]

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
                        (Hosted Map.empty Map.empty Map.empty)
                        (Copy gid [ses])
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
                ses = [alsoSigned newerSignature (honest w)]
            r <-
                posted "/kel" $
                    encodeSignedEvent (alsoSigned newerSignature (honest w))
            r `shouldBe` refused
            copy <-
                posted "/groups" $
                    encodeCopy (Copy (eventPrefix (event (honest w))) [ses])
            copy `shouldBe` refused

    it "keeps a store that holds it from opening, and says why" $ do
        w <- world
        withDb $ \path -> do
            withKels path (const (pure ()))
            let SignedEvent{event = e, signatures} =
                    alsoSigned newerSignature (honest w)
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
            opened <- try (withKels path (const (pure ())))
            case opened of
                Left err ->
                    show (err :: IOException)
                        `shouldSatisfy` (T.unpack reason `isInfixOf`)
                Right () -> expectationFailure "the store opened"
