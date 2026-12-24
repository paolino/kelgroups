-- | The address of a server as the admins of a group vote it, as
-- | `KelGroups.Address` on the server: a host name, with a port when it is
-- | not the usual one, and nothing else. One server has one spelling, so
-- | that two addresses are the same when their texts are: lower case, no
-- | scheme, no path, no final dot, and neither `:443` nor `:80`.
module KelGroups.Client.Address
  ( Address
  , address
  , addressText
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (all, any)
import Data.Int as Int
import Data.Maybe (Maybe(..))
import Data.String (Pattern(..), contains, split, toLower)
import Data.String.CodeUnits as CU

-- | An address in its only spelling.
newtype Address = Address String

derive instance eqAddress :: Eq Address
derive instance ordAddress :: Ord Address

instance showAddress :: Show Address where
  show (Address t) = t

addressText :: Address -> String
addressText (Address t) = t

-- | Read an address, or say what is wrong with it.
address :: String -> Either String Address
address t
  | contains (Pattern "://") t = Left "leave out https:// and the like"
  | any (\c -> contains (Pattern c) t) [ "/", "?", "#", "@", " " ] =
      Left "only the host name, with its port if it has one"
  | toLower t /= t = Left "write it in lower case"
  | otherwise =
      case Array.uncons (split (Pattern ":") t) of
        Just { head: name, tail: port }
          | CU.length name > 253 || not (all label (split (Pattern ".") name)) ->
              Left "not a host name"
          | port == [ "443" ] || port == [ "80" ] -> Left "leave out the usual port"
          | not (portOk port) -> Left "not a port"
        _ -> Right (Address t)
      where
      label l =
        l /= "" && CU.length l <= 63
          && all (\c -> isDigit c || c == '-' || (c >= 'a' && c <= 'z')) (CU.toCharArray l)
          && CU.take 1 l /= "-"
          && CU.takeRight 1 l /= "-"
      portOk = case _ of
        [] -> true
        [ p ] -> p /= "" && CU.length p <= 5 && all isDigit (CU.toCharArray p)
          && CU.take 1 p /= "0"
          && any (_ <= 65535) (Int.fromString p)
        _ -> false
      isDigit c = c >= '0' && c <= '9'
