-- | The key of a group, and what is locked with it: the recipe of
-- | `KelGroups.Locked`, byte for byte, where it is explained. The two locks
-- | of a copy are X25519, from `tweetnacl`, and ML-KEM-768, from
-- | `@noble/post-quantum`; both libraries see the members' secrets.
module KelGroups.Client.Locked
  ( GroupKey
  , Place
  , newGroupKey
  , groupKey
  , groupKeyBytes
  , fingerprint
  , Recipe
  , recipe
  , Keys
  , quantumOf
  , isQuantumKey
  , copySize
  , copyFor
  , openCopy
  , lockBefore
  , openBefore
  , newNonce
  , lockContent
  , openContent
  ) where

import Prelude

import Data.Array as Array
import Data.ArrayBuffer.Types (Uint8Array)
import Data.Function.Uncurried (Fn2, Fn3, Fn4, Fn5, runFn2, runFn3, runFn4, runFn5)
import Data.Maybe (Maybe(..))
import Data.Nullable (Nullable, toMaybe)
import Effect (Effect)
import FFI.KeyBytes (toArray)

-- | 32 random bytes, once.
newtype GroupKey = GroupKey Uint8Array

instance Eq GroupKey where
  eq (GroupKey a) (GroupKey b) = toArray a == toArray b

-- | The group and the head the action goes on from, empty for the first.
type Place = { group :: String, head :: String }

foreign import randomImpl :: Int -> Effect Uint8Array
foreign import fingerprintImpl :: Fn2 Place Uint8Array Uint8Array
foreign import quantumOfImpl :: Uint8Array -> Uint8Array
-- | How many bytes a copy has.
foreign import copySize :: Int
foreign import copyForImpl :: Fn5 Place Uint8Array String Uint8Array Uint8Array Uint8Array
foreign import openCopyImpl :: Fn4 Place String Uint8Array Uint8Array (Nullable Uint8Array)

-- | Whether this base64url text of 1184 bytes is an ML-KEM public key, by the
-- | check of FIPS 203.
foreign import isQuantumKey :: String -> Boolean
foreign import lockBeforeImpl :: Fn3 Place Uint8Array Uint8Array Uint8Array
foreign import openBeforeImpl :: Fn3 Place Uint8Array Uint8Array (Nullable Uint8Array)
foreign import lockContentImpl :: Fn5 Place Uint8Array String Uint8Array String Uint8Array
foreign import openContentImpl :: Fn4 Place Uint8Array String Uint8Array (Nullable String)

newGroupKey :: Effect GroupKey
newGroupKey = GroupKey <$> randomImpl 32

groupKey :: Uint8Array -> Maybe GroupKey
groupKey b
  | Array.length (toArray b) == 32 = Just (GroupKey b)
  | otherwise = Nothing

groupKeyBytes :: GroupKey -> Uint8Array
groupKeyBytes (GroupKey b) = b

fingerprint :: Place -> GroupKey -> Uint8Array
fingerprint p (GroupKey k) = runFn2 fingerprintImpl p k

-- | The name and number of the recipe by which copies are made, written
-- | with every change of key.
type Recipe = { name :: String, number :: Int }

recipe :: Recipe
recipe = { name: "x25519-ml-kem-768", number: 1 }

-- | The two public keys of a member: Ed25519, 32 bytes, and ML-KEM-768,
-- | 1184 bytes.
type Keys = { member :: String, signing :: Uint8Array, quantum :: Uint8Array }

-- | The ML-KEM public key made from the seed of a signing key, to be
-- | written with it.
quantumOf :: Uint8Array -> Uint8Array
quantumOf = quantumOfImpl

-- | For a member with these keys. With what is no key the copy is zeros.
copyFor :: Place -> GroupKey -> Keys -> Uint8Array
copyFor p (GroupKey k) m = runFn5 copyForImpl p k m.member m.signing m.quantum

-- | The copy made in this place for this member, with the seed of the key
-- | they sign with.
openCopy :: Place -> String -> Uint8Array -> Uint8Array -> Maybe GroupKey
openCopy p who seed copy = GroupKey <$> toMaybe (runFn4 openCopyImpl p who seed copy)

lockBefore :: Place -> GroupKey -> GroupKey -> Uint8Array
lockBefore p (GroupKey k) (GroupKey before) = runFn3 lockBeforeImpl p k before

openBefore :: Place -> GroupKey -> Uint8Array -> Maybe GroupKey
openBefore p (GroupKey k) locked = GroupKey <$> toMaybe (runFn3 openBeforeImpl p k locked)

-- | 24 random bytes, new for everything that is locked.
newNonce :: Effect Uint8Array
newNonce = randomImpl 24

lockContent :: Place -> GroupKey -> String -> Uint8Array -> String -> Uint8Array
lockContent p (GroupKey k) = runFn5 lockContentImpl p k

openContent :: Place -> GroupKey -> String -> Uint8Array -> Maybe String
openContent p (GroupKey k) who locked = toMaybe (runFn4 openContentImpl p k who locked)
