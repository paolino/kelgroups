-- | The values both implementations of the recipe read, and the base64url
-- | that keys are written in.
module Test.Vectors
  ( MlKemCase
  , CopyCase
  , mlKem
  , copies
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
  , key :: Uint8Array
  , seed :: Uint8Array
  , signing :: Uint8Array
  , quantum :: Uint8Array
  , copy :: Uint8Array
  }

foreign import mlKemImpl :: Effect (Array MlKemCase)
foreign import copiesImpl :: Effect (Array CopyCase)
foreign import base64Url :: Uint8Array -> String

mlKem :: Effect (Array MlKemCase)
mlKem = mlKemImpl

copies :: Effect (Array CopyCase)
copies = copiesImpl
