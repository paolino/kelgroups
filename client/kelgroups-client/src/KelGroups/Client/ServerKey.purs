-- | The key a server signs its answers with, as `KelGroups.ServerKey` on
-- | the server: an Ed25519 key in canonical CESR, 44 characters that begin
-- | with D. The group says which one it accepts: in its first action, by a
-- | vote, or with the vote that moves it.
module KelGroups.Client.ServerKey
  ( ServerKey
  , serverKey
  , serverKeyText
  , noServerKey
  , signedBy
  ) where

import Prelude

import Data.Either (Either(..))
import Data.Maybe (isJust)
import KelGroups.Client.Kel (canonical, signaturesMeet)
import Keri.Cesr.DerivationCode (DerivationCode(..))

newtype ServerKey = ServerKey String

derive instance eqServerKey :: Eq ServerKey

instance showServerKey :: Show ServerKey where
  show (ServerKey t) = t

serverKeyText :: ServerKey -> String
serverKeyText (ServerKey t) = t

-- | Read a key, or say what is wrong with it.
serverKey :: String -> Either String ServerKey
serverKey t
  | isJust (canonical Ed25519PubKey t) = Right (ServerKey t)
  | otherwise = Left "not the key of a server: 44 characters that begin with D"

-- | That of a group with no action yet. Nothing is signed by it.
noServerKey :: ServerKey
noServerKey = ServerKey ""

-- | Whether this is the key's signature of the text.
signedBy :: ServerKey -> String -> String -> Boolean
signedBy (ServerKey k) text signature =
  signaturesMeet [ k ] 1 text [ { index: 0, signature } ]
