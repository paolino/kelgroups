-- | JSON as the server writes it, read and written without loss.
-- |
-- | An event's SAID and signatures are over its bytes, and a group's times
-- | are whole numbers of any size. JavaScript's `JSON` keeps neither: it
-- | rounds integers past 2^53 and lists integer-like keys first. A value
-- | read here keeps its source text; `canonical` writes a value the client
-- | builds as the server would: keys in code point order, whole numbers in
-- | full.
module KelGroups.Client.Exact
  ( Exact
  , parseExact
  , exactRaw
  , exactString
  , exactObject
  , exactArray
  , exactInteger
  , valueExact
  , canonical
  , plain
  ) where

import Prelude

import Data.Argonaut.Core (Json)
import Data.Either (Either(..))
import Data.Maybe (Maybe(..))
import Foreign.Object (Object)
import JS.BigInt (BigInt)
import JS.BigInt as BigInt

-- | A JSON value together with its source text.
foreign import data Exact :: Type

foreign import parseExactImpl
  :: (String -> Either String Exact)
  -> (Exact -> Either String Exact)
  -> String
  -> Either String Exact

-- | Read one JSON document; an object with a key twice is refused.
parseExact :: String -> Either String Exact
parseExact = parseExactImpl Left Right

-- | The bytes the value was read from.
foreign import exactRaw :: Exact -> String

foreign import exactStringImpl
  :: Maybe String -> (String -> Maybe String) -> Exact -> Maybe String

foreign import exactObjectImpl
  :: Maybe (Object Exact)
  -> (Object Exact -> Maybe (Object Exact))
  -> Exact
  -> Maybe (Object Exact)

foreign import exactArrayImpl
  :: Maybe (Array Exact)
  -> (Array Exact -> Maybe (Array Exact))
  -> Exact
  -> Maybe (Array Exact)

foreign import exactDigitsImpl
  :: Maybe String -> (String -> Maybe String) -> Exact -> Maybe String

-- | The value of a string.
exactString :: Exact -> Maybe String
exactString = exactStringImpl Nothing Just

-- | The members of an object.
exactObject :: Exact -> Maybe (Object Exact)
exactObject = exactObjectImpl Nothing Just

-- | The elements of an array.
exactArray :: Exact -> Maybe (Array Exact)
exactArray = exactArrayImpl Nothing Just

-- | A whole number that is not negative, of any size.
exactInteger :: Exact -> Maybe BigInt
exactInteger x = exactDigitsImpl Nothing Just x >>= BigInt.fromString

-- | The value as an ordinary JavaScript one, for an application to read:
-- | numbers past 2^53 are rounded in it.
foreign import valueExact :: Exact -> Json

-- | The server's canonical text of a value.
foreign import canonical :: Json -> String

-- | Whether a canonical text holds only whole numbers, and no backspace nor
-- | form feed: KERI programs write those in another way.
foreign import plain :: String -> Boolean
