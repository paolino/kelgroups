-- | The key of a group and its copies. The written values are those of
-- | `LockedSpec` on the server's side, where the recipe is implemented apart.
module Test.LockedSpec (checks) where

import Prelude

import Data.Array as Array
import Data.ArrayBuffer.Types (Uint8Array)
import Data.Int (hexadecimal, toStringAs)
import Data.Maybe (Maybe(..))
import Data.String (joinWith, length)
import Data.Tuple (Tuple(..))
import Effect.Aff (Aff)
import FFI.KeyBytes (fromArray, fromSeed, toArray)
import KelGroups.Client.Locked (GroupKey, Place, copyFor, fingerprint, groupKey, groupKeyBytes, lockBefore, lockContent, openBefore, openContent, openCopy)
import Test.Check (check, examples, property)
import Test.QuickCheck (Result(..), (===))
import Test.QuickCheck.Gen (Gen, chooseInt, vectorOf)

hex :: Uint8Array -> String
hex = joinWith "" <<< map two <<< toArray
  where
  two b = let s = toStringAs hexadecimal b in if length s == 1 then "0" <> s else s

from :: Int -> Int -> Uint8Array
from n len = fromArray (Array.range n (n + len - 1))

place :: Place
place = { group: "EGroup", head: "EHead" }

bytes :: Int -> Gen Uint8Array
bytes n = fromArray <$> vectorOf n (chooseInt 0 255)

withKey :: Uint8Array -> (GroupKey -> Result) -> Result
withKey b f = case groupKey b of
  Just k -> f k
  Nothing -> Failed "not a key"

opened :: Maybe GroupKey -> Maybe String
opened = map (hex <<< groupKeyBytes)

signs :: Uint8Array -> Uint8Array
signs = _.publicKey <<< fromSeed

both :: Result -> Result -> Result
both Success r = r
both r _ = r

checks :: Array (Aff Boolean)
checks =
  [ check "locked/bytes" "the same bytes as on the server's side"
      [ examples
          [ Tuple "name" $ withKey (from 1 32) \k -> hex (fingerprint place k)
              === "9d5798b27ae0fb02a5242447357c4fc2649d31498e0e45e8ad3177bd188d5848"
          , Tuple "copy" $ withKey (from 1 32) \k -> hex (copyFor place k "EAnna" (signs (from 64 32)))
              === "ab1497bef41f19e35b2951d58714f317ba316bd526fa808d961c9c4e3274ef0dd1bef91a73fbe4db1f01bc5d0842217fdb8f0d1e10007dfdb4ffb4d9024a3458244250431e9771d259efb1135fe24455"
          , Tuple "the key before" $ withKey (from 1 32) \k -> withKey (from 200 32) \b -> hex (lockBefore place k b)
              === "dea4dc23bad7caaf966057ad9cb00970ba12c7a81ed8a00e12f99a1330bccbbe71b2325297cc2d483ceb9464bad8aa68"
          , Tuple "a key nothing can be locked with" $ withKey (from 1 32) \k ->
              hex (copyFor place k "EAnna" (fromArray (Array.cons 1 (Array.replicate 31 0))))
                === joinWith "" (Array.replicate 80 "00")
          ]
      ]
  , check "locked/open" "each opens their own, and nobody another's"
      [ property "copies" 20 do
          k <- bytes 32
          mine <- bytes 32
          other <- bytes 32
          pure $ withKey k \g -> do
            let copy = copyFor place g "EAnna" (signs mine)
            both (opened (openCopy mine copy) === Just (hex k)) (opened (openCopy other copy) === Nothing)
      , property "the key before" 20 do
          new <- bytes 32
          old <- bytes 32
          pure $ withKey new \n -> withKey old \o -> do
            let locked = lockBefore place n o
            both (opened (openBefore place n locked) === Just (hex old))
              (opened (openBefore (place { head = "ELater" }) n locked) === Nothing)
      , property "what is written" 20 do
          k <- bytes 32
          nonce <- bytes 24
          n <- chooseInt 0 600
          let text = joinWith "" (Array.replicate n "è")
          pure $ withKey k \g -> do
            let locked = lockContent place g "EAnna" nonce text
            both (openContent place g "EAnna" locked === Just text)
              (both (openContent place g "EBruno" locked === Nothing) (mod (Array.length (toArray locked) - 40) 256 === 0))
      ]
  ]
