{- |
Module      : MlKemSpec
Description : ML-KEM-768 against the standard's published values
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

The library the recipe of "KelGroups.Locked" uses, against the values NIST
publishes for FIPS 203. The browser client checks its own library against the
same file.
-}
module MlKemSpec (spec) where

import Control.Monad (forM_)
import Crypto.PubKey.ML_KEM
    ( Ciphertext
    , DecapsulationKey
    , EncapsulationKey
    , ML_KEM_768
    , decapsulate
    , decode
    , encapsulateWith
    , encode
    , generateWith
    )
import Data.Aeson (Object, eitherDecodeFileStrict, (.:))
import Data.Aeson.Key qualified as Key
import Data.Aeson.Types (Parser, parseEither)
import Data.ByteArray (convert)
import Data.ByteArray.Encoding (Base (Base16), convertFromBase)
import Data.ByteString (ByteString)
import Data.Proxy (Proxy (Proxy))
import Data.Text (Text)
import Data.Text.Encoding qualified as TE
import Test.Hspec (Spec, describe, expectationFailure, it, shouldBe)

file :: FilePath
file = "test/vectors/ml-kem-768.json"

kem :: Proxy ML_KEM_768
kem = Proxy

public :: ByteString -> Maybe (EncapsulationKey ML_KEM_768)
public = decode kem

secret :: ByteString -> Maybe (DecapsulationKey ML_KEM_768)
secret = decode kem

sealed :: ByteString -> Maybe (Ciphertext ML_KEM_768)
sealed = decode kem

bytes :: Object -> Text -> Parser ByteString
bytes o k = do
    t <- o .: Key.fromText k
    either fail pure (convertFromBase Base16 (TE.encodeUtf8 t))

written :: EncapsulationKey ML_KEM_768 -> ByteString
written = encode

-- | Every case of one list in the file, of which there are so many.
cases :: Text -> Int -> (Object -> Parser a) -> (a -> IO ()) -> IO ()
cases name howMany parse check =
    eitherDecodeFileStrict file >>= \case
        Left e -> expectationFailure e
        Right o -> case parseEither (\v -> (v .: Key.fromText name :: Parser [Object]) >>= traverse parse) o of
            Left e -> expectationFailure e
            Right found -> do
                length found `shouldBe` howMany
                forM_ found check

spec :: Spec
spec = describe "ML-KEM-768 and the values of FIPS 203" $ do
    it "makes the public key of a seed" $
        cases
            "keyGen"
            5
            (\o -> (,,) <$> bytes o "d" <*> bytes o "z" <*> bytes o "ek")
            $ \(d, z, ek) ->
                fmap (written . fst) (generateWith kem d z)
                    `shouldBe` Just ek

    it "seals for a public key with given randomness" $
        cases
            "encapsulate"
            5
            ( \o ->
                (,,,)
                    <$> bytes o "ek"
                    <*> bytes o "m"
                    <*> bytes o "c"
                    <*> bytes o "k"
            )
            $ \(ek, m, c, k) -> do
                let made = public ek >>= (`encapsulateWith` m)
                fmap (\(s, ct) -> (convert s, convert ct)) made
                    `shouldBe` Just (k, c)

    it "opens what was sealed, and something else of what was damaged" $
        cases
            "decapsulate"
            10
            (\o -> (,,) <$> bytes o "dk" <*> bytes o "c" <*> bytes o "k")
            $ \(dk, c, k) ->
                (convert <$> (decapsulate <$> secret dk <*> sealed c))
                    `shouldBe` Just k

    it "takes a public key only when it is one" $
        cases
            "encapsulationKeyCheck"
            10
            (\o -> (,) <$> o .: "valid" <*> bytes o "ek")
            $ \(valid, ek) ->
                maybe False (const True) (public ek) `shouldBe` valid
