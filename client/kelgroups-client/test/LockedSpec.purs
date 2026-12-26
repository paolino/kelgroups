-- | The key of a group and its copies. The written values are those of
-- | `LockedSpec` on the server's side, where the recipe is implemented apart;
-- | the written copies and the published values of ML-KEM are in files that
-- | both read.
module Test.LockedSpec (checks) where

import Prelude

import Data.Array as Array
import Data.ArrayBuffer.Types (Uint8Array)
import Data.Int (hexadecimal, toStringAs)
import Data.Maybe (Maybe(..))
import Data.String (joinWith, length)
import Data.Tuple (Tuple(..))
import Effect.Aff (Aff)
import Effect.Class (liftEffect)
import FFI.KeyBytes (fromArray, fromSeed, toArray)
import KelGroups.Client.Locked (GroupKey, Keys, Place, copyFor, copySize, fingerprint, groupKey, groupKeyBytes, lockBefore, lockContent, openBefore, openContent, openCopy, quantumOf)
import Test.Check (check, effectful, examples, property)
import Test.QuickCheck (Result(..), (===))
import Test.QuickCheck.Gen (Gen, chooseInt, vectorOf)
import Test.Vectors (copies, mlKem)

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

-- | The two public keys of who signs with the key of this seed.
keysOf :: Uint8Array -> Keys
keysOf seed = { member: "EAnna", signing: signs seed, quantum: quantumOf seed }

-- | Opening a copy made in `place` for `keysOf` a member.
open :: Uint8Array -> Uint8Array -> Maybe GroupKey
open = openCopy place "EAnna"

none :: String
none = joinWith "" (Array.replicate copySize "00")

both :: Result -> Result -> Result
both Success r = r
both r _ = r

checks :: Array (Aff Boolean)
checks =
  [ check "locked/bytes" "the same bytes as on the server's side"
      [ examples
          [ Tuple "name" $ withKey (from 1 32) \k -> hex (fingerprint place k)
              === "9d5798b27ae0fb02a5242447357c4fc2649d31498e0e45e8ad3177bd188d5848"
          , Tuple "the key before" $ withKey (from 1 32) \k -> withKey (from 200 32) \b -> hex (lockBefore place k b)
              === "dea4dc23bad7caaf966057ad9cb00970ba12c7a81ed8a00e12f99a1330bccbbe71b2325297cc2d483ceb9464bad8aa68"
          ]
      ]
  , check "locked/written" "the same copies as on the server's side, both ways"
      [ effectful "copies" do
          cases <- liftEffect copies
          pure $ Array.concatMap
            ( \c ->
                [ Tuple "count" (Array.length cases === 3)
                , Tuple "public key" $ hex (quantumOf c.seed) === hex c.quantum
                , Tuple "made" $ withKey c.key \k ->
                    hex (copyFor c.place k { member: c.member, signing: c.signing, quantum: c.quantum })
                      === hex c.copy
                , Tuple "opened" $ opened (openCopy c.place c.member c.seed c.copy) === Just (hex c.key)
                ]
            )
            cases
      ]
  , check "locked/ml-kem" "ML-KEM-768 and the values of FIPS 203"
      [ effectful "published" do
          cases <- liftEffect mlKem
          pure $ [ Tuple "count" (Array.length cases === 30) ]
            <> map (\c -> Tuple c.label (c.got === c.want)) cases
      ]
  , check "locked/two" "a copy needs both secrets, and there is none with one lock"
      [ property "one secret" 10 do
          k <- bytes 32
          mine <- bytes 32
          other <- bytes 32
          pure $ withKey k \g -> do
            let
              half a b = copyFor place g { member: "EAnna", signing: signs a, quantum: quantumOf b }
              shut seed copy = opened (open seed copy) === Nothing
            both (shut mine (half mine other))
              ( both (shut other (half mine other))
                  (both (shut mine (half other mine)) (shut other (half other mine)))
              )
      , let
          anna = keysOf (from 64 32)
          good = toArray anna.quantum
          weak =
            [ anna { signing = fromArray (Array.cons 1 (Array.replicate 31 0)) }
            , anna { signing = fromArray (Array.replicate 31 7) }
            , anna { quantum = fromArray [] }
            , anna { quantum = fromArray (Array.take 1183 good) }
            , anna { quantum = fromArray (Array.snoc good 0) }
            , anna { quantum = fromArray (Array.replicate 1184 255) }
            ]
        in
          examples $ Array.mapWithIndex
            ( \i keys -> Tuple ("no key " <> show i) $ withKey (from 1 32) \k ->
                hex (copyFor place k keys) === none
            )
            weak
      ]
  , check "locked/where" "a copy opens only where and for whom it was made"
      [ property "moved" 10 do
          k <- bytes 32
          mine <- bytes 32
          pure $ withKey k \g -> do
            let
              copy = copyFor place g (keysOf mine)
              at p who = opened (openCopy p who mine copy)
            both (at place "EAnna" === Just (hex k))
              ( both (at place { head = "ELater" } "EAnna" === Nothing)
                  ( both (at place { group = "EOther" } "EAnna" === Nothing)
                      (at place "EBruno" === Nothing)
                  )
              )
      ]
  , check "locked/open" "each opens their own, and nobody another's"
      [ property "copies" 20 do
          k <- bytes 32
          mine <- bytes 32
          other <- bytes 32
          pure $ withKey k \g -> do
            let copy = copyFor place g (keysOf mine)
            both (opened (open mine copy) === Just (hex k))
              ( both (opened (open other copy) === Nothing)
                  (Array.length (toArray copy) === 1168)
              )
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
