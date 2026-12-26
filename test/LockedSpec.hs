{-# LANGUAGE RecordWildCards #-}

{- |
Module      : LockedSpec
Description : The key of a group and its copies
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

The written values are those of @Test.LockedSpec@ in the browser client,
where the recipe is implemented apart. The written copies are in a file that
both read.
-}
module LockedSpec (spec) where

import Control.Monad (forM_)
import Crypto.Error (throwCryptoError)
import Crypto.Hash (SHA512 (SHA512), hashWith)
import Crypto.PubKey.Curve25519 qualified as X25519
import Crypto.PubKey.Ed25519 qualified as Ed25519
import Data.Aeson (Object, eitherDecodeFileStrict, (.:))
import Data.Aeson.Key qualified as Key
import Data.Aeson.Types (Parser, parseEither)
import Data.Bits (xor)
import Data.ByteArray (convert)
import Data.ByteArray.Encoding
    ( Base (Base16)
    , convertFromBase
    , convertToBase
    )
import Data.ByteString (ByteString)
import Data.ByteString qualified as B
import Data.Foldable (fold)
import Data.Maybe (fromJust)
import Data.Text.Encoding qualified as TE
import KelGroups.Locked
import KelGroups.X25519 (agree, publicOf)
import Test.Hspec
    ( Spec
    , describe
    , expectationFailure
    , it
    , shouldBe
    )
import Test.QuickCheck
    ( Gen
    , choose
    , forAll
    , vector
    , vectorOf
    , (.&&.)
    , (=/=)
    , (===)
    )

hex :: ByteString -> ByteString
hex = convertToBase Base16

from :: Int -> Int -> ByteString
from n len = B.pack (map fromIntegral [n .. n + len - 1])

place :: Place
place = Place "EGroup" "EHead"

key :: GroupKey
key = fromJust (groupKey (from 1 32))

-- | For one member alone.
copyFor :: Place -> GroupKey -> Keys -> ByteString
copyFor p k = fold . copiesFor p k . pure

-- | The two public keys of who signs with the key of this seed.
keysOf :: ByteString -> Keys
keysOf seed = Keys "EAnna" (signs seed) (quantumOf seed)

-- | Opening a copy made in 'place' for 'keysOf' a member.
open :: ByteString -> ByteString -> Maybe GroupKey
open = openCopy place "EAnna"

-- | Nothing locked.
empty :: ByteString
empty = B.replicate copySize 0

-- | A copy as the browser client makes it too.
data Written = Written
    { writtenPlace :: Place
    , writtenKey :: ByteString
    , writtenSeed :: ByteString
    , writtenKeys :: Keys
    , writtenCopy :: ByteString
    }

written :: Object -> Parser Written
written o =
    Written
        <$> (Place <$> o .: "group" <*> o .: "head")
        <*> at "key"
        <*> at "seed"
        <*> (Keys <$> o .: "member" <*> at "signing" <*> at "quantum")
        <*> at "copy"
  where
    at name = do
        t <- o .: Key.fromText name
        either fail pure (convertFromBase Base16 (TE.encodeUtf8 t))

signs :: ByteString -> ByteString
signs = convert . Ed25519.toPublic . throwCryptoError . Ed25519.secretKey

bytes :: Int -> Gen ByteString
bytes n = B.pack <$> vector n

-- | Another text of the same length.
altered :: ByteString -> Gen ByteString
altered b = do
    i <- choose (0, B.length b - 1)
    d <- choose (1, 255)
    let (x, y) = B.splitAt i b
    pure (x <> B.cons (B.head y `xor` d) (B.tail y))

spec :: Spec
spec = describe "the key of a group" $ do
    it "makes the same bytes as in the browser" $ do
        let anna = signs (from 64 32)
            wrote = lockContent place key "EAnna" (from 9 24) (TE.encodeUtf8 "pane è")
        hex anna
            `shouldBe` "2543b92ff1095511476adc8369db6ddc933665a11978dda1404ee1066ca9559d"
        hex (fingerprint place key)
            `shouldBe` "9d5798b27ae0fb02a5242447357c4fc2649d31498e0e45e8ad3177bd188d5848"
        hex (lockBefore place key (fromJust (groupKey (from 200 32))))
            `shouldBe` "dea4dc23bad7caaf966057ad9cb00970ba12c7a81ed8a00e12f99a1330bccbbe\
                       \71b2325297cc2d483ceb9464bad8aa68"
        fmap (B.take 32 . convert . hashWith SHA512) wrote
            `shouldBe` Just
                "\xbb\x50\xe7\xf5\x15\x56\xac\x5c\x05\x87\x82\x2e\xf4\x0e\xba\xb8\
                \\xca\xa0\x74\x1f\xf6\xaa\xa0\x28\x5d\x5b\xd4\x1e\x03\x7e\xed\x3c"

    it "makes and opens the copies the browser does" $
        eitherDecodeFileStrict "test/vectors/copies.json" >>= \case
            Left e -> expectationFailure e
            Right o -> case parseEither
                (\v -> (v .: "copies" :: Parser [Object]) >>= traverse written)
                o of
                Left e -> expectationFailure e
                Right cases -> do
                    length cases `shouldBe` 3
                    forM_ cases $ \Written{..} -> do
                        (keysOf writtenSeed){memberId = memberId writtenKeys}
                            `shouldBe` writtenKeys
                        let k = fromJust (groupKey writtenKey)
                        copyFor writtenPlace k writtenKeys
                            `shouldBe` writtenCopy
                        ( groupKeyBytes
                                <$> openCopy
                                    writtenPlace
                                    (memberId writtenKeys)
                                    writtenSeed
                                    writtenCopy
                            )
                            `shouldBe` Just writtenKey

    it "is found in one's own copy, and in no other or altered one" $
        forAll ((,,) <$> bytes 32 <*> bytes 32 <*> bytes 32) $
            \(k, mine, other) ->
                let group = fromJust (groupKey k)
                    copy = copyFor place group (keysOf mine)
                in  forAll (altered copy) $ \wrong ->
                        (groupKeyBytes <$> open mine copy) === Just k
                            .&&. (groupKeyBytes <$> open other copy) === Nothing
                            .&&. (groupKeyBytes <$> open mine wrong) === Nothing
                            .&&. B.length copy === 1168

    it "opens for who has both secrets, and not for who has one" $
        forAll ((,,) <$> bytes 32 <*> bytes 32 <*> bytes 32) $
            \(k, mine, other) ->
                let group = fromJust (groupKey k)
                    half a b =
                        copyFor place group (Keys "EAnna" (signs a) (quantumOf b))
                    opens seed = fmap groupKeyBytes . open seed
                in  opens mine (half mine other) === Nothing
                        .&&. opens other (half mine other) === Nothing
                        .&&. opens mine (half other mine) === Nothing
                        .&&. opens other (half other mine) === Nothing

    it "has other copies for another place, key or group key" $
        forAll ((,,) <$> bytes 32 <*> bytes 32 <*> bytes 32) $
            \(k, mine, other) ->
                let group = fromJust (groupKey k)
                    them = keysOf mine
                    copy = copyFor place group them
                in  copy =/= copyFor (Place "EGroup" "ELater") group them
                        .&&. copy =/= copyFor (Place "EOther" "EHead") group them
                        .&&. copy =/= copyFor place group (keysOf other)
                        .&&. copy =/= copyFor place key them

    it "opens only where and for whom it was made" $
        forAll ((,) <$> bytes 32 <*> bytes 32) $
            \(k, mine) ->
                let group = fromJust (groupKey k)
                    copy = copyFor place group (keysOf mine)
                    at p who = groupKeyBytes <$> openCopy p who mine copy
                in  at place "EAnna" === Just k
                        .&&. at (Place "EGroup" "ELater") "EAnna" === Nothing
                        .&&. at (Place "EOther" "EHead") "EAnna" === Nothing
                        .&&. at place "EBruno" === Nothing
                        .&&. copy =/= copyFor place group (keysOf mine){memberId = "EBruno"}

    it "is the same for a member alone and among others"
        $ forAll
            ((,) <$> bytes 32 <*> (choose (0, 9) >>= \n -> vectorOf n (bytes 32)))
        $ \(k, seeds) ->
            let group = fromJust (groupKey k)
                them = map keysOf seeds
            in  copiesFor place group them === map (copyFor place group) them

    it "has a copy, of zeros, for a key nothing can be locked with" $ do
        let annas = from 64 32
            anna = keysOf annas
            curveless =
                [ anna{signingKey = k}
                | k <-
                    [ B.cons 1 (B.replicate 31 0)
                    , B.replicate 32 0
                    , B.cons 0xec (B.replicate 30 255) <> "\DEL"
                    , B.replicate 31 7
                    ]
                ]
            quantumless =
                [ anna{quantumKey = k}
                | k <-
                    [ B.empty
                    , B.take 1183 (quantumKey anna)
                    , quantumKey anna <> "\0"
                    , B.replicate 1184 255
                    ]
                ]
            weak = curveless <> quantumless
        copiesFor place key weak `shouldBe` map (const empty) weak
        -- and it is nobody else's trouble
        copiesFor place key (anna : weak <> [anna])
            `shouldBe` [copyFor place key anna]
                <> map (const empty) weak
                <> [copyFor place key anna]
        fmap groupKeyBytes (open annas empty) `shouldBe` Nothing

    it "is agreed on as crypton does" $
        forAll ((,) <$> bytes 32 <*> bytes 32) $ \(mine, theirs) -> do
            let public = convert . X25519.toPublic . throwCryptoError . X25519.secretKey
                shared =
                    convert
                        ( X25519.dh
                            (throwCryptoError (X25519.publicKey (public theirs :: ByteString)))
                            (throwCryptoError (X25519.secretKey mine))
                        )
            publicOf mine `shouldBe` Just (public mine)
            agree mine (public theirs) `shouldBe` Just shared

    it "gives the one before, in its place only" $
        forAll ((,) <$> bytes 32 <*> bytes 32) $
            \(new, old) ->
                let n = fromJust (groupKey new)
                    o = fromJust (groupKey old)
                    locked = lockBefore place n o
                in  (groupKeyBytes <$> openBefore place n locked) === Just old
                        .&&. (groupKeyBytes <$> openBefore place o (lockBefore place n o))
                            === Nothing
                        .&&. (groupKeyBytes <$> openBefore (Place "EGroup" "ELater") n locked)
                            === Nothing

    it
        "locks what is written, for one signer and place, and hides its length"
        $ forAll
            ((,,) <$> bytes 24 <*> bytes 32 <*> (choose (0, 600) >>= bytes))
        $ \(nonce, k, text) ->
            let group = fromJust (groupKey k)
                locked = fromJust (lockContent place group "EAnna" nonce text)
            in  forAll (altered locked) $ \wrong ->
                    openContent place group "EAnna" locked === Just text
                        .&&. openContent place group "EBruno" locked === Nothing
                        .&&. openContent (Place "EGroup" "ELater") group "EAnna" locked === Nothing
                        .&&. openContent place group "EAnna" wrong === Nothing
                        .&&. (B.length locked - 40) `mod` 256 === 0
