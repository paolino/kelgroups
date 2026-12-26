-- | What a server signs: read in one spelling, held against a history and
-- | against another answer (`KelGroups.Client.Said`), and how a sync says
-- | what it is worth.
module Test.SaidSpec (checks) where

import Prelude

import Data.Argonaut.Core (fromObject, fromString, stringify)
import Data.Argonaut.Core as J
import Data.Argonaut.Parser (jsonParser)
import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (fold)
import Data.Maybe (Maybe(..), isJust, isNothing)
import Data.Tuple (Tuple(..))
import Effect.Aff (Aff)
import Effect.Class (liftEffect)
import FFI.TextEncoder (encodeUtf8)
import FFI.TweetNaCl as NaCl
import Foreign.Object as Object
import JS.BigInt as BigInt
import KelGroups.Client.Group (Word(..), viewRecord)
import KelGroups.Client.Said (Answer(..), answerText, clash, contradicts, holds, readAnswer, saidIn)
import KelGroups.Client.Sync (Transport, syncHeard)
import Keri.Cesr.DerivationCode (DerivationCode(..))
import Keri.Cesr.Encode as Cesr
import Test.Check (check, effectful, examples)
import Test.FakeServer (fakeTransport, newFake)
import Test.Fixtures (genKeys, otherKey, pubKey, testKey)
import Test.QuickCheck (Result(..), (===))
import Test.QuickCheck.Gen (randomSampleOne)
import Test.World (genTeamAt, kels)

last :: String -> Int -> String -> Int -> Answer
last group count d at = Last { group, count: BigInt.fromInt count, last: d, at: BigInt.fromInt at }

refusal :: Maybe String -> Answer
refusal head = Refusal { action: "a", head, tip: "p", at: BigInt.fromInt 5 }

-- | An index with this said beside it.
saying :: String -> String -> String -> Transport -> Transport
saying key text signature t = t
  { getIndex = \g -> do
      r <- t.getIndex g
      pure case jsonParser r.body of
        Right j -> r { body = stringify (J.caseJsonObject j (fromObject <<< Object.insert "said" said) j) }
        Left _ -> r
  }
  where
  said = fromObject $ Object.fromFoldable
    [ Tuple "key" (fromString key)
    , Tuple "text" (fromString text)
    , Tuple "signature" (fromString signature)
    ]

checks :: Array (Aff Boolean)
checks =
  [ check "said/text" "an answer is read as it is written, and in no other spelling"
      [ examples $
          map (\a -> Tuple (show a) (readAnswer (answerText a) === Just a))
            [ last "g" 3 "d" 7, refusal Nothing, refusal (Just "h") ]
            <> map (\t -> Tuple (show t) (readAnswer t === Nothing))
              [ "kelgroups last\ng\n01\nd\n5"
              , "kelgroups last\ng\n1\nd\n5\n"
              , "kelgroups last\ng\n1\nd"
              , "kelgroups last\ng\n-1\nd\n5"
              , "kelgroups last\r\ng\n1\nd\n5"
              , "kelgroups last\ng\n1000000000000000\nd\n5"
              , "kelgroups read\ng\n1\nd\n5"
              , "kelgroups refused\na\n-\n5"
              , ""
              ]
      ]
  , check "said/clash" "two answers clash when one history cannot give both"
      [ examples
          [ is "another action at the same place" true (clash (last "g" 3 "d" 7) (last "g" 3 "e" 7))
          , is "fewer actions later" true (clash (last "g" 3 "d" 7) (last "g" 2 "e" 8))
          , is "the other way round" true (clash (last "g" 2 "e" 8) (last "g" 3 "d" 7))
          , is "fewer at the same second" false (clash (last "g" 3 "d" 7) (last "g" 2 "e" 7))
          , is "more actions later" false (clash (last "g" 3 "d" 7) (last "g" 4 "e" 8))
          , is "the same again" false (clash (last "g" 3 "d" 7) (last "g" 3 "d" 9))
          , is "of another group" false (clash (last "g" 3 "d" 7) (last "h" 3 "e" 7))
          , is "a refusal" false (clash (last "g" 3 "d" 7) (refusal Nothing))
          ]
      ]
  , check "said/history" "a history denies an answer when it has something else at that place"
      [ examples
          [ is "so" false (contradicts "g" [ "a", "b", "c" ] (last "g" 2 "b" 7))
          , is "another" true (contradicts "g" [ "a", "b", "c" ] (last "g" 2 "c" 7))
          , is "not so far" true (contradicts "g" [ "a", "b" ] (last "g" 3 "c" 7))
          , is "no such place" true (contradicts "g" [ "a", "b" ] (last "g" 0 "a" 7))
          , is "another group" false (contradicts "g" [ "a" ] (last "h" 3 "c" 7))
          ]
      ]
  , check "said/sync" "the group is read all the same, and the answer is worth what its key and the history say"
      [ effectful "one group, answered in every way" do
          keys <- liftEffect (randomSampleOne genKeys)
          case Array.head keys.pairs of
            Nothing -> pure [ Tuple "keys" (Failed "none") ]
            Just pair -> do
              let key = pubKey pair
              t <- liftEffect (randomSampleOne (genTeamAt key (BigInt.fromInt 1000)))
              served <- fakeTransport <$> liftEffect (newFake t.world.group t.world.head (kels t.world))
              let
                n = Array.length t.world.log
                sign text = Cesr.encode
                  { code: Ed25519Sig, raw: NaCl.sign (encodeUtf8 text) pair.secretKey }
                so = answerText (last t.world.group n t.world.head 1001)
                other = answerText (last t.world.group n (fold [ t.world.head, "x" ]) 1001)
                elsewhere = answerText (last "g" n t.world.head 1001)
                hear tr = syncHeard tr t.world.group Nothing
                worth name want tr = do
                  r <- hear tr
                  pure $ Tuple name case r of
                    Right { view, word }
                      | (viewRecord view).head /= t.world.head -> Failed "another group"
                      | otherwise -> named word === want
                    Left why -> Failed (show why)
              array <-
                sequenceA'
                  [ worth "as it is" "agreed" (saying key so (sign so) served)
                  , worth "another last action" "denied" (saying key other (sign other) served)
                  , worth "another group" "unsigned" (saying key elsewhere (sign elsewhere) served)
                  , worth "a changed text" "unsigned" (saying key so (sign other) served)
                  , worth "a key it is not signed with" "unsigned" (saying testKey so (sign so) served)
                  , worth "no key" "unsigned" (saying "key" so (sign so) served)
                  , worth "nothing said" "unsigned" served
                  ]
              -- the same answer to a group that accepts another key
              t' <- liftEffect (randomSampleOne (genTeamAt otherKey (BigInt.fromInt 1000)))
              served' <- fakeTransport <$> liftEffect (newFake t'.world.group t'.world.head (kels t'.world))
              let so' = answerText (last t'.world.group (Array.length t'.world.log) t'.world.head 1001)
              r <- syncHeard (saying key so' (sign so') served') t'.world.group Nothing
              pure $ Array.snoc array $ Tuple "a key the group does not accept" case r of
                Right { word } -> named word === "other key"
                Left why -> Failed (show why)
      ]
  , check "said/wire" "what is under said is read, or nothing"
      [ examples
          [ is "whole" true (isJust (from ("{\"said\":{\"key\":\"" <> testKey <> "\",\"text\":\"t\",\"signature\":\"s\"}}")))
          , is "and holds with no such signature" true
              (isNothing (from ("{\"said\":{\"key\":\"" <> testKey <> "\",\"text\":\"t\",\"signature\":\"s\"}}") >>= holds))
          , is "no key" true (isNothing (from "{\"said\":{\"key\":\"\",\"text\":\"t\",\"signature\":\"s\"}}"))
          , is "null" true (isNothing (from "{\"said\":null}"))
          , is "absent" true (isNothing (from "{}"))
          ]
      ]
  ]
  where
  is name want got = Tuple name (got === want)
  from t = case jsonParser t of
    Right j -> saidIn j
    Left _ -> Nothing
  named = case _ of
    Unsigned -> "unsigned"
    OtherKey _ -> "other key"
    Denied _ -> "denied"
    Agreed _ -> "agreed"
  sequenceA' = Array.foldM (\acc x -> Array.snoc acc <$> x) []
