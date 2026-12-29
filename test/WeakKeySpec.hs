{- |
Module      : WeakKeySpec
Description : Keys anybody can sign for, and second signatures
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

The library that checks signatures takes both: each case here shows first
that it does, so that the refusal is ours.
-}
module WeakKeySpec (spec) where

import Crypto.Error (maybeCryptoError)
import Crypto.PubKey.Ed25519 qualified as Ed
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.ByteString.Char8 qualified as BC
import Data.Either (isRight)
import Data.Foldable (for_)
import Data.Maybe (fromMaybe)
import Data.Text (Text)
import KelGroups.Kel (signaturesMeet)
import KelGroups.ServerKey (serverKey)
import Keri.Cesr.DerivationCode (DerivationCode (..))
import Keri.Cesr.Encode qualified as Cesr
import Keri.Cesr.Primitive (Primitive (..))
import Keri.Crypto.Ed25519 qualified as Ed25519
import Test.Hspec (Spec, describe, it, shouldBe, shouldSatisfy)

spec :: Spec
spec = describe "KelGroups.Kel (who can sign for a key)" $ do
    it "takes no key that anybody can sign for" $
        for_ weak $ \(name, key) -> do
            let forged = filter (\m -> library key m nobodys) messages
            (name, null forged) `shouldBe` (name, False)
            (name, filter (\m -> ours key m nobodys) messages)
                `shouldBe` (name, [])
            (name, isRight (serverKey (keyText key))) `shouldBe` (name, False)

    it
        "takes the one signature made with the key, and no second one made from it"
        $ do
            pair <- Ed25519.generateKeyPair
            let key = Ed25519.publicKeyBytes (Ed25519.publicKey pair)
            serverKey (keyText key) `shouldSatisfy` isRight
            for_ messages $ \m -> do
                let good = Ed25519.sign pair m
                    second = BS.take 32 good <> little (number (BS.drop 32 good) + order)
                (ours key m good, library key m good) `shouldBe` (True, True)
                (ours key m second, library key m second) `shouldBe` (False, True)

-- | A signature that needs no secret: the neutral point, and zero.
nobodys :: ByteString
nobodys = one <> BS.replicate 32 0

one :: ByteString
one = BS.cons 1 (BS.replicate 31 0)

messages :: [ByteString]
messages = [BC.pack ("message " <> show n) | n <- [1 .. 64 :: Int]]

-- | One of each order a point can have, below that of the group.
weak :: [(String, ByteString)]
weak =
    [ ("order 1", one)
    , ("order 2", BS.cons 0xec (BS.replicate 30 0xff) <> BS.singleton 0x7f)
    , ("order 4", BS.replicate 32 0)
    , ("order 4, the other", BS.replicate 31 0 <> BS.singleton 0x80)
    ,
        ( "order 8"
        , BS.pack
            [ 0xc7
            , 0x17
            , 0x6a
            , 0x70
            , 0x3d
            , 0x4d
            , 0xd8
            , 0x4f
            , 0xba
            , 0x3c
            , 0x0b
            , 0x76
            , 0x0d
            , 0x10
            , 0x67
            , 0x0f
            , 0x2a
            , 0x20
            , 0x53
            , 0xfa
            , 0x2c
            , 0x39
            , 0xcc
            , 0xc6
            , 0x4e
            , 0xc7
            , 0xfd
            , 0x77
            , 0x92
            , 0xac
            , 0x03
            , 0x7a
            ]
        )
    ]

ours :: ByteString -> ByteString -> ByteString -> Bool
ours key m sig =
    signaturesMeet
        [keyText key]
        1
        m
        [(0, Cesr.encode Primitive{code = Ed25519Sig, raw = sig})]

library :: ByteString -> ByteString -> ByteString -> Bool
library key m sig = fromMaybe False $ do
    k <- maybeCryptoError (Ed.publicKey key)
    s <- maybeCryptoError (Ed.signature sig)
    pure (Ed.verify k m s)

keyText :: ByteString -> Text
keyText raw = Cesr.encode Primitive{code = Ed25519PubKey, raw}

order :: Integer
order = 2 ^ (252 :: Int) + 27742317777372353535851937790883648493

number :: ByteString -> Integer
number = BS.foldr' (\b n -> n * 256 + toInteger b) 0

little :: Integer -> ByteString
little =
    BS.pack
        . map (fromInteger . (`mod` 256))
        . take 32
        . iterate (`div` 256)
