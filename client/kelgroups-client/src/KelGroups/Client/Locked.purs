-- | The key of a group, and what is locked with it: the recipe of
-- | `KelGroups.Locked`, byte for byte, where it is explained.
module KelGroups.Client.Locked
  ( GroupKey
  , Place
  , newGroupKey
  , groupKey
  , groupKeyBytes
  , fingerprint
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
foreign import copyForImpl :: Fn4 Place Uint8Array String Uint8Array Uint8Array
foreign import openCopyImpl :: Fn2 Uint8Array Uint8Array (Nullable Uint8Array)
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

-- | For the member of this identifier who signs with this Ed25519 key.
copyFor :: Place -> GroupKey -> String -> Uint8Array -> Uint8Array
copyFor p (GroupKey k) = runFn4 copyForImpl p k

-- | With the seed of the key the member signs with.
openCopy :: Uint8Array -> Uint8Array -> Maybe GroupKey
openCopy seed copy = GroupKey <$> toMaybe (runFn2 openCopyImpl seed copy)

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
