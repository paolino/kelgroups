-- | What an identity says of itself: INV-61-INCEPTION/unit. The cases
-- | are written from the wire form of the library (`KelGroups.Kel`); the
-- | end-to-end check gives the same bytes to the server.
module Test.PurposeSpec
  ( checks
  , Says
  , Case
  , cases
  ) where

import Prelude

import Data.Argonaut.Core
  ( Json
  , fromNumber
  , fromObject
  , fromString
  , jsonNull
  )
import Data.Array as Array
import Data.Either (Either(..))
import Data.Maybe (Maybe(..), fromMaybe)
import Data.String.CodeUnits (drop)
import Data.Tuple (Tuple(..))
import Effect.Aff (Aff)
import Effect.Class (liftEffect)
import Foreign.Object as Object
import KelGroups.Client.Kel
  ( Purpose(..)
  , SyncRefusal(..)
  , eventText
  , inception
  , kelQuantumFor
  , kelHome
  , kelIntroduction
  , validateKel
  )
import Keri.Crypto.Digest (computeSaid)
import Test.Check (check, effectful, property)
import Test.Fixtures
  ( commit
  , foundPurpose
  , genKeys
  , genKeysN
  , inceptAs
  , inceptWith
  , joinPurpose
  , pubKey
  , quantumText
  , rotateAs
  )
import Test.QuickCheck (Result(..), (===))
import Test.QuickCheck.Gen (randomSampleOne)
import Test.Vectors (base64Url, keyChecks)

-- | What an accepted inception says.
type Says = { purpose :: Purpose, introduction :: Maybe String }

-- | The anchors of an inception, and what it then says; nothing when it
-- | is refused.
type Case = { name :: String, anchors :: Array Json, says :: Maybe Says }

group :: String
group = computeSaid "a group"

shown :: String
shown = computeSaid "an introduction"

obj :: Array (Tuple String Json) -> Json
obj = fromObject <<< Object.fromFoldable

text :: String -> String -> Tuple String Json
text k v = Tuple k (fromString v)

cases :: Array Case
cases = accepted <> map refused
  [ Tuple "nothing" []
  , Tuple "two purposes" [ foundPurpose, foundPurpose ]
  , Tuple "no object" [ fromString "found" ]
  , Tuple "an empty object" [ obj [] ]
  , Tuple "another word" [ obj [ text "t" "leave" ] ]
  , Tuple "a number for the word" [ obj [ Tuple "t" (fromNumber 1.0) ] ]
  , Tuple "founding, and a group" [ obj [ text "group" group, text "t" "found" ] ]
  , Tuple "joining no group" [ obj [ text "t" "join" ] ]
  , Tuple "joining null" [ obj [ Tuple "group" jsonNull, text "t" "join" ] ]
  , Tuple "a group that is no digest" [ joinPurpose "g" ]
  , Tuple "a key for a group"
      [ joinPurpose "DAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" ]
  , Tuple "an introduction that is null"
      [ obj [ Tuple "introduction" jsonNull, text "t" "found" ] ]
  , Tuple "an introduction that is no digest"
      [ obj [ text "introduction" "me", text "t" "found" ] ]
  , Tuple "a key for an introduction"
      [ obj
          [ text "introduction" "DAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
          , text "t" "found"
          ]
      ]
  , Tuple "a digest with more after it, for a group"
      [ joinPurpose (group <> "x") ]
  , Tuple "two digests for an introduction"
      [ obj [ text "introduction" (shown <> group), text "t" "found" ] ]
  , Tuple "another label"
      [ obj [ text "name" "Anna", text "t" "found" ] ]
  , Tuple "something else" [ obj [ text "x" "y" ] ]
  ]
  where
  refused (Tuple name anchors) = { name, anchors, says: Nothing }
  accepted =
    [ { name: "founding"
      , anchors: [ foundPurpose ]
      , says: Just { purpose: Found, introduction: Nothing }
      }
    , { name: "founding, introduced"
      , anchors: [ obj [ text "introduction" shown, text "t" "found" ] ]
      , says: Just { purpose: Found, introduction: Just shown }
      }
    , { name: "joining"
      , anchors: [ joinPurpose group ]
      , says: Just { purpose: Join group, introduction: Nothing }
      }
    , { name: "joining, introduced"
      , anchors:
          [ obj
              [ text "group" group
              , text "introduction" shown
              , text "t" "join"
              ]
          ]
      , says: Just { purpose: Join group, introduction: Just shown }
      }
    ]

checks :: Array (Aff Boolean)
checks =
  [ check "INV-61-INCEPTION/unit"
      "an inception says that it founds a group or which group it joins, with at most one introduction, and nothing else"
      (map judged cases <> Array.mapMaybe written cases)
  , check "INV-80-QUANTUM/unit"
      "an inception and a rotation write the member's ML-KEM key, and it is found by their signing key"
      [ property "inception" 2 do
          cur <- genKeys
          nxt <- genKeys
          let
            q = fromMaybe "" (quantumText <$> Array.head cur.pairs)
            founding extra = validateKel
              (inceptWith [ obj ([ text "t" "found" ] <> extra) ] identity cur nxt).events
            with v = founding [ Tuple "quantum" v ]
          pure $
            map why
              [ with (fromString q)
              , founding []
              , with (fromString (drop 4 q))
              , with (fromString (q <> "AAAA"))
              , with (fromString (drop 1 q <> "!"))
              , with jsonNull
              ] === [ Nothing ] <> Array.replicate 5 (Just "noQuantumKey")
      , property "rotation" 2 do
          cur <- genKeys
          nxt <- genKeys
          later <- genKeys
          let
            id = inceptAs [ foundPurpose ] cur nxt
            q = fromMaybe "" (quantumText <$> Array.head nxt.pairs)
            key = text "quantum" q
            rotated anchors =
              let Tuple _ id' = rotateAs anchors later id in validateKel id'.events
          pure $
            map (why <<< rotated)
              [ [ obj [ key ] ]
              , []
              , [ obj [] ]
              , [ obj [ text "quantum" (drop 4 q) ] ]
              , [ obj [ key ], obj [ key ] ]
              , [ obj [ key, text "t" "found" ] ]
              , [ fromString q ]
              ] === [ Nothing ] <> Array.replicate 6 (Just "noQuantumKey")
      , property "found by the signing key" 2 do
          cur <- genKeys
          nxt <- genKeys
          later <- genKeys
          let
            id = inceptAs [ foundPurpose ] cur nxt
            written' keys = quantumText <$> Array.head keys.pairs
            Tuple _ id' = rotateAs
              [ obj [ text "quantum" (fromMaybe "" (written' nxt)) ] ]
              later
              id
            found keys = validateKel id'.events <#> \kel ->
              kelQuantumFor kel (fromMaybe "" (pubKey <$> Array.head keys.pairs))
          pure $ [ found cur, found nxt, found later ] ===
            [ Right (written' cur), Right (written' nxt), Right Nothing ]
      , property "of the first signing key, not of another listed before" 2 do
          both <- genKeysN 2 1
          later <- genKeys
          let
            second = both { pairs = Array.drop 1 both.pairs, threshold = 1 }
            id = inceptAs [ foundPurpose ] both second
            Tuple _ id' = rotateAs
              (map (\kp -> obj [ text "quantum" (quantumText kp) ]) second.pairs)
              later
              id
          pure $
            ( validateKel id'.events <#> \kel ->
                map (kelQuantumFor kel <<< pubKey) both.pairs
            ) === Right (map (Just <<< quantumText) both.pairs)
      , effectful "a published key only when it is one" do
          cases <- liftEffect keyChecks
          cur <- liftEffect (randomSampleOne genKeys)
          nxt <- liftEffect (randomSampleOne genKeys)
          let
            judged c =
              let
                key = text "quantum" (base64Url c.ek)
                made = validateKel
                  (inceptWith [ obj [ text "t" "found", key ] ] identity cur nxt).events
                Tuple _ id' = rotateAs [ obj [ key ] ] cur (inceptAs [ foundPurpose ] cur nxt)
                expected = if c.valid then Nothing else Just "noQuantumKey"
              in
                [ why made, why (validateKel id'.events) ] === [ expected, expected ]
          pure $ [ Tuple "count" (Array.length cases === 10) ]
            <> Array.mapWithIndex (\i c -> Tuple ("key " <> show i) (judged c)) cases
      ]
  ]
  where
  why = case _ of
    Left (KelInvalid r) -> Just r.reason
    Left other -> Just (show other)
    Right _ -> Nothing

  judged c = property c.name 2 do
    cur <- genKeys
    nxt <- genKeys
    let
      id = inceptAs c.anchors cur nxt
      said = map
        (\k -> Tuple (kelHome k) (kelIntroduction k))
        (validateKel id.events)
    pure case c.says of
      Just s ->
        let
          home = case s.purpose of
            Found -> id.prefix
            Join g -> g
        in
          said === Right (Tuple home s.introduction)
      Nothing -> said === Left
        (KelInvalid { prefix: id.prefix, s: 0, reason: "noGroupNamed" })

  written c = c.says <#> \s -> property (c.name <> ", as written here") 2 do
    cur <- genKeys
    nxt <- genKeys
    let
      id = inceptAs c.anchors cur nxt
      made = inception
        { purpose: s.purpose
        , introduction: s.introduction
        , keys: map pubKey cur.pairs
        , signingThreshold: cur.threshold
        , nextKeys: map commit nxt.pairs
        , nextThreshold: nxt.threshold
        , quantum: fromMaybe "" (quantumText <$> Array.head cur.pairs)
        }
    pure $ fromMaybe (Failed "no event") do
      se <- Array.head id.events
      pure (eventText made === eventText se.event)
