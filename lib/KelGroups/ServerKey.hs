{-# LANGUAGE NamedFieldPuns #-}

{- |
Module      : KelGroups.ServerKey
Description : The key a server signs with
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

A server signs what it says ("KelGroups.Said") with one Ed25519 key. A
group accepts the key of its server when it is founded, and another one by
a decision of its admins, so everybody who has the history of the group
knows which key counts at any moment of it. The key is written as KERI
writes the key of a member: 44 characters, the first a @D@, in one spelling.
-}
module KelGroups.ServerKey
    ( -- * The public key
      ServerKey
    , serverKey
    , serverKeyText
    , noServerKey
    , signedBy

      -- * The server's own
    , ServerSigner
    , newSigner
    , signerFrom
    , signerSeed
    , signerKey
    , signWith
    ) where

import Crypto.PubKey.Ed25519 qualified as Ed
import Data.ByteString (ByteString)
import Data.Maybe (isJust)
import Data.Text (Text)
import KelGroups.Kel (canonical, signaturesMeet)
import Keri.Cesr.DerivationCode (DerivationCode (..))
import Keri.Cesr.Encode qualified as Cesr
import Keri.Cesr.Primitive (Primitive (..))
import Keri.Crypto.Ed25519 (KeyPair (..))
import Keri.Crypto.Ed25519 qualified as Ed25519

-- | A public key in its only spelling.
newtype ServerKey = ServerKey {serverKeyText :: Text}
    deriving stock (Show, Eq, Ord)

-- | Read a key, or say what is wrong with it.
serverKey :: Text -> Either Text ServerKey
serverKey t
    | isJust (canonical Ed25519PubKey t) = Right (ServerKey t)
    | otherwise =
        Left "not the key of a server: 44 characters that begin with D"

-- | What stands where there is no group yet: no server has this key.
noServerKey :: ServerKey
noServerKey = ServerKey ""

-- | Whether the text carries a signature of this key.
signedBy :: ServerKey -> ByteString -> Text -> Bool
signedBy (ServerKey k) msg sig = signaturesMeet [k] 1 msg [(0, sig)]

-- | A server's own key, with its secret.
newtype ServerSigner = ServerSigner KeyPair

newSigner :: IO ServerSigner
newSigner = ServerSigner <$> Ed25519.generateKeyPair

-- | The key of a seed of 32 bytes.
signerFrom :: ByteString -> Either String ServerSigner
signerFrom seed = do
    secretKey <- Ed25519.secretKeyFromBytes seed
    pure
        (ServerSigner KeyPair{secretKey, publicKey = Ed.toPublic secretKey})

-- | The secret to keep, and 'signerFrom' reads again.
signerSeed :: ServerSigner -> ByteString
signerSeed (ServerSigner KeyPair{secretKey}) = Ed25519.secretKeyBytes secretKey

signerKey :: ServerSigner -> ServerKey
signerKey (ServerSigner KeyPair{publicKey}) =
    ServerKey
        ( Cesr.encode
            Primitive
                { code = Ed25519PubKey
                , raw = Ed25519.publicKeyBytes publicKey
                }
        )

signWith :: ServerSigner -> ByteString -> Text
signWith (ServerSigner pair) msg =
    Cesr.encode Primitive{code = Ed25519Sig, raw = Ed25519.sign pair msg}
