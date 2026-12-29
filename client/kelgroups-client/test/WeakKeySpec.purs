-- | Keys anybody can sign for, and second signatures. The library that checks
-- | signatures takes both: each case shows first that it does, so that the
-- | refusal is the client's.
module Test.WeakKeySpec (checks) where

import Prelude

import Data.Array as Array
import Data.ArrayBuffer.Types (Uint8Array)
import Data.Either (isRight)
import Data.Tuple (Tuple(..))
import Effect.Aff (Aff)
import Effect.Class (liftEffect)
import FFI.KeyBytes (fromArray, toArray)
import FFI.TextEncoder (encodeUtf8)
import FFI.TweetNaCl as NaCl
import KelGroups.Client.Kel (signaturesMeet)
import KelGroups.Client.ServerKey (serverKey)
import Keri.Cesr.DerivationCode (DerivationCode(..))
import Keri.Cesr.Encode as Cesr
import Test.Check (check, effectful, examples)
import Test.Fixtures (genPair)
import Test.QuickCheck ((===))
import Test.QuickCheck.Gen (randomSampleOne)

checks :: Array (Aff Boolean)
checks =
  [ check "weak/key" "a key that anybody can sign for is no key of a member or of a server"
      [ examples $ weak >>= \(Tuple name bytes) ->
          let
            key = fromArray bytes
          in
            [ Tuple (name <> ", as the library has it") (Array.any (\m -> library key m nobodys) messages === true)
            , Tuple name (Array.filter (\m -> ours key m nobodys) messages === [])
            , Tuple (name <> ", of a server") (isRight (serverKey (keyText key)) === false)
            ]
      , examples $ written >>= \(Tuple name bytes) ->
          [ Tuple name (isRight (serverKey (keyText (fromArray bytes))) === false) ]
      ]
  , check "weak/signature" "a signature is taken in its one form"
      [ effectful "of a new key" do
          pair <- liftEffect (randomSampleOne genPair)
          pure $
            [ Tuple "the key" (isRight (serverKey (keyText pair.publicKey)) === true) ]
              <> do
                m <- messages
                let good = NaCl.sign (encodeUtf8 m) pair.secretKey
                let second = fromArray (Array.take 32 (toArray good) <> plusOrder (Array.drop 32 (toArray good)))
                [ Tuple m (ours pair.publicKey m good === true)
                , Tuple (m <> ", second form, as the library has it") (library pair.publicKey m second === true)
                , Tuple (m <> ", second form") (ours pair.publicKey m second === false)
                ]
      ]
  ]

messages :: Array String
messages = map (\n -> "message " <> show n) (Array.range 1 64)

-- | A signature that needs no secret: the neutral point, and zero.
nobodys :: Uint8Array
nobodys = fromArray (one <> Array.replicate 32 0)

one :: Array Int
one = [ 1 ] <> Array.replicate 31 0

-- | The eight points of small order.
weak :: Array (Tuple String (Array Int))
weak =
  [ Tuple "order 1" one
  , Tuple "order 2" ([ 236 ] <> Array.replicate 30 255 <> [ 127 ])
  , Tuple "order 4" (Array.replicate 32 0)
  , Tuple "order 4, the other" (otherSide (Array.replicate 32 0))
  , Tuple "order 8, first" eight
  , Tuple "order 8, second" (otherSide eight)
  , Tuple "order 8, third" eight'
  , Tuple "order 8, fourth" (otherSide eight')
  ]
  where
  eight = [ 199, 23, 106, 112, 61, 77, 216, 79, 186, 60, 11, 118, 13, 16, 103, 15, 42, 32, 83, 250, 44, 57, 204, 198, 78, 199, 253, 119, 146, 172, 3, 122 ]
  eight' = [ 38, 232, 149, 143, 194, 178, 39, 176, 69, 195, 244, 137, 242, 239, 152, 240, 213, 223, 172, 5, 211, 198, 51, 57, 177, 56, 2, 136, 109, 83, 252, 5 ]

-- | Points written in another way than their own.
written :: Array (Tuple String (Array Int))
written =
  map (\n -> Tuple ("the field and " <> show (n - 237)) ([ n ] <> Array.replicate 30 255 <> [ 127 ])) (Array.range 237 255)
    <> map (\n -> Tuple ("the field and " <> show (n - 237) <> ", the other side") ([ n ] <> Array.replicate 31 255)) (Array.range 237 255)
    <> [ Tuple "order 1, the other side" (otherSide one), Tuple "order 2, the other side" ([ 236 ] <> Array.replicate 31 255) ]

otherSide :: Array Int -> Array Int
otherSide bytes = Array.take 31 bytes <> map (_ + 128) (Array.drop 31 bytes)

-- | A number with the order of the group added, both with the lowest byte first.
plusOrder :: Array Int -> Array Int
plusOrder s = (Array.foldl add { carry: 0, out: [] } (Array.zip s order)).out
  where
  add { carry, out } (Tuple a b) = let t = a + b + carry in { carry: t / 256, out: Array.snoc out (t `mod` 256) }
  order = [ 237, 211, 245, 92, 26, 99, 18, 88, 214, 156, 247, 162, 222, 249, 222, 20 ] <> Array.replicate 15 0 <> [ 16 ]

ours :: Uint8Array -> String -> Uint8Array -> Boolean
ours key m sig = signaturesMeet [ keyText key ] 1 m [ { index: 0, signature: Cesr.encode { code: Ed25519Sig, raw: sig } } ]

library :: Uint8Array -> String -> Uint8Array -> Boolean
library key m sig = NaCl.verify (encodeUtf8 m) sig key

keyText :: Uint8Array -> String
keyText raw = Cesr.encode { code: Ed25519PubKey, raw }
