-- | The values both implementations of the recipe read, and the base64url
-- | that keys are written in.
module Test.Vectors
  ( MlKemCase
  , CopyCase
  , KeyCheck
  , keyChecks
  , mlKem
  , copies
  , Refusals
  , refusals
  , base64Url
  ) where

import Data.ArrayBuffer.Types (Uint8Array)
import Effect (Effect)
import KelGroups.Client.Locked (Place)

-- | A published case and whether the library answers it.
type MlKemCase = { label :: String, got :: Boolean, want :: Boolean }

-- | A copy as the server's side makes it.
type CopyCase =
  { place :: Place
  , member :: String
  , key :: Uint8Array
  , seed :: Uint8Array
  , signing :: Uint8Array
  , quantum :: Uint8Array
  , copy :: Uint8Array
  }

-- | A published key that is one or is not.
type KeyCheck = { ek :: Uint8Array, valid :: Boolean }

-- | A signed history of a group, and actions on its head that are refused,
-- | each for one reason first. Events are in their wire form.
type Refusals =
  { group :: String
  , events :: Array String
  , cases :: Array { label :: String, refused :: String, action :: String }
  }

foreign import refusalsImpl :: Effect Refusals
foreign import keyChecksImpl :: Effect (Array KeyCheck)
foreign import mlKemImpl :: Effect (Array MlKemCase)
foreign import copiesImpl :: Effect (Array CopyCase)
foreign import base64Url :: Uint8Array -> String

keyChecks :: Effect (Array KeyCheck)
keyChecks = keyChecksImpl

mlKem :: Effect (Array MlKemCase)
mlKem = mlKemImpl

copies :: Effect (Array CopyCase)
copies = copiesImpl

refusals :: Effect Refusals
refusals = refusalsImpl
