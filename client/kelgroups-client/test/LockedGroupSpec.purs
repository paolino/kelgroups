-- | A group that has a key, as a client replays it: what the server asks of
-- | a key is asked again here. What is locked is not opened, so the bytes
-- | are of the right length and nothing else. Anchors are written from the
-- | wire form of the server's `KelGroups.Group`.
module Test.LockedGroupSpec (checks) where

import Prelude

import Data.Argonaut.Core (Json, fromArray, fromNumber, fromObject, fromString, jsonNull, toObject)
import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, maybe)
import Data.String.CodeUnits (fromCharArray)
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Effect.Aff (Aff)
import Foreign.Object as Object
import JS.BigInt as BigInt
import KelGroups.Client.Group (GroupView, Payload(..), noLocking, replayGroup, signLocked, viewRecord)
import KelGroups.Client.Kel (SyncRefusal(..), validateKel)
import Test.Check (check, property)
import Test.Fixtures (actionAnchor, addP, appP, approveP, configJ, configureM, digestOf, genKeys, genesisAnchorAt, interact, presentP, proposeP, pubKey, testKey, testTime)
import Test.QuickCheck (Result(..), (===))
import Test.QuickCheck.Gen (Gen)
import Test.World (Team, World, genTeam, ident, kels, rotateIn)

-- | So many characters of base64url, all zero bits.
zeros :: Int -> String
zeros n = fromCharArray (Array.replicate n 'A')

obj :: Array (Tuple String Json) -> Json
obj = fromObject <<< Object.fromFoldable

copy :: Tuple String String -> Json
copy (Tuple who key) = obj
  [ Tuple "for" (fromString who), Tuple "with" (fromString key), Tuple "copy" (fromString (zeros 1558)) ]

recipeJ :: String -> Number -> Json
recipeJ name number =
  obj [ Tuple "name" (fromString name), Tuple "number" (fromNumber number) ]

-- | A new key with these copies, after the key brought by this action.
keyFrom :: Maybe String -> Array Json -> Tuple String Json
keyFrom before copies = Tuple "key" $ obj
  [ Tuple "recipe" (recipeJ "x25519-ml-kem-768" 1.0)
  , Tuple "print" (fromString (zeros 43))
  , Tuple "copies" (fromArray copies)
  , Tuple "back" $ before # maybe jsonNull \d ->
      obj [ Tuple "at" (fromString d), Tuple "key" (fromString (zeros 64)) ]
  ]

content :: Tuple String Json
content = Tuple "locked" (fromString (zeros 40))

-- | The key a person signs with.
keyOf :: World -> String -> String
keyOf w x = fromMaybe "" (ident x w >>= \i -> pubKey <$> Array.head i.current.pairs)

-- | A right new key for these.
keyFor :: World -> Array String -> Tuple String Json
keyFor w who = keyFrom (Just w.head) (map copy (Array.sort (map (\x -> Tuple x (keyOf w x)) who)))

-- | Sign a payload with these beside it.
puts :: String -> Json -> Array (Tuple String Json) -> World -> World
puts s payload carried w = signs s (actionAnchor w.time w.group w.head payload) carried w

signs :: String -> Json -> Array (Tuple String Json) -> World -> World
signs s anchor carried w = case ident s w of
  Nothing -> w
  Just i ->
    let
      whole = foldl (\o (Tuple k v) -> Object.insert k v o) (fromMaybe Object.empty (toObject anchor)) carried
      Tuple se i' = interact [ fromObject whole ] i
    in
      w
        { ids = Map.insert s i' w.ids
        , head = digestOf se
        , log = Array.snoc w.log { signer: s, digest: digestOf se, event: se }
        }

-- | Nobody has acted yet.
blank :: Team -> World
blank t = t.world { ids = map first t.world.ids, log = [], head = "" }
  where
  first i = case Array.head i.events of
    Just se -> i { events = [ se ], sn = 0, tip = digestOf se }
    Nothing -> i

founded :: Team -> World
founded t = signs t.a (genesisAnchorAt testKey testTime) [ keyFrom Nothing [ copy (Tuple t.a (keyOf w t.a)) ] ] w
  where
  w = blank t

-- | The founder let the second in, with a new key.
two :: Team -> World
two t = puts t.a (addP t.b) [ keyFor w [ t.a, t.b ], content ] w
  where
  w = founded t

replayed :: World -> Either SyncRefusal GroupView
replayed w = do
  vs <- traverse (\(Tuple p es) -> Tuple p <$> validateKel es) (kels w)
  replayGroup w.group w.head (Map.fromFoldable vs)

heldBy :: World -> Either SyncRefusal (Maybe (Array { member :: String, key :: String }))
heldBy = map (_.locked <<< viewRecord) <<< replayed

-- | The last action is refused so.
refuses :: String -> World -> Result
refuses cls w = map (const unit) (replayed w)
  === Left (RuleViolation { digest: w.head, class: cls })

-- | The last action's signer has no readable history.
unreadable :: World -> Result
unreadable w = case replayed w of
  Left (KelInvalid { reason: "notAGroupAction" }) -> Success
  other -> Failed (show other)

allOf :: Array (Tuple String Result) -> Result
allOf = foldl one Success
  where
  one Success (Tuple name (Failed why)) = Failed (name <> ": " <> why)
  one r _ = r

versionJ :: Number -> Json
versionJ n = fromObject (Object.insert "rules" (fromNumber n) (fromMaybe Object.empty (toObject (configJ 1000000000.0 600.0))))

-- | The founder proposes and approves it.
votes :: Team -> Json -> World -> World
votes t m w = puts t.a (approveP w'.head) [] w'
  where
  w' = puts t.a (proposeP m) [] w

team :: (Team -> Array (Tuple String Result)) -> Gen Result
team f = allOf <<< f <$> genTeam

checks :: Array (Aff Boolean)
checks =
  [ check "locked-group/replayed" "a group that has a key replays, and says for whom its key is"
      [ property "with content, and without" 5 $ team \t ->
          let
            w = puts t.b presentP [ content ] (two t)
          in
            [ Tuple "two" $ heldBy w === Right (Just (Array.sortWith _.member (map (\x -> { member: x, key: keyOf w x }) [ t.a, t.b ])))
            , Tuple "nothing beside it" $ heldBy (puts t.a presentP [] w) === heldBy w
            , Tuple "a group without" $ heldBy t.world === Right Nothing
            ]
      , property "a key replaced since, and the new key made for it" 5 do
          t <- genTeam
          let before = two t
          after <- rotateIn t.b before
          let w = puts t.a presentP [ keyFor after [ t.a, t.b ], content ] after
          pure $ allOf
            [ Tuple "before" $ heldBy after === heldBy before
            , Tuple "after" $ map (map (map _.key)) (heldBy w) === Right (Just (map (keyOf w) (Array.sort [ t.a, t.b ])))
            ]
      , property "what a client signs is what is written here" 5 $ team \t ->
          let
            w = two t
            mine = do
              i <- ident t.b w
              { prefix: t.b, secretKey: _ } <<< _.secretKey <$> Array.head i.current.pairs
            carried = noLocking
              { content = Just (zeros 40)
              , keyChange = Just
                  { recipe: { name: "x25519-ml-kem-768", number: 1 }
                  , print: zeros 43
                  , back: Just { at: w.head, locked: zeros 64 }
                  , copies: map (\x -> { member: x, with: keyOf w x, locked: zeros 1558 }) (Array.sort [ t.a, t.b ])
                  }
              }
          in
            [ Tuple "the same action" $ case replayed w, mine of
                Right v, Just s -> map digestOf (signLocked s testTime v Present carried)
                  === Right (puts t.b presentP [ keyFor w [ t.a, t.b ], content ] w).head
                other, _ -> Failed (show other)
            ]
      ]
  , check "locked-group/refused" "what the server refuses about a key"
      [ property "each by its name" 5 do
          t <- genTeam
          stranger <- genKeys
          let
            w = two t
            one = founded t
            strange = fromMaybe "" (pubKey <$> Array.head stranger.pairs)
          pure $ allOf
            [ Tuple "content in a group without a key" $ refuses "notLocked" (puts t.a presentP [ content ] t.world)
            , Tuple "a key in a group without one" $ refuses "notLocked" (puts t.a presentP [ keyFor t.world [ t.a, t.b ] ] t.world)
            , Tuple "for the application, in clear" $ refuses "inClear" (puts t.a (appP (fromString "x")) [] w)
            , Tuple "somebody let in without a key" $ refuses "keyNeeded" (puts t.a (addP t.b) [ content ] one)
            , Tuple "no copy for the newcomer" $ refuses "keyNotForThem" (puts t.a (addP t.b) [ keyFor one [ t.a ] ] one)
            , Tuple "a copy for a stranger" $ refuses "keyNotForThem" (puts t.a presentP [ keyFor w [ t.a, t.b, t.c ] ] w)
            , Tuple "for a key that was never theirs" $ refuses "keyNotForThem"
                (puts t.a presentP [ keyFrom (Just w.head) (map copy (Array.sort [ Tuple t.a (keyOf w t.a), Tuple t.b strange ])) ] w)
            ]
      , property "a change of key of another recipe, and of another size" 3 do
          t <- genTeam
          let
            w = two t
            both = map copy (Array.sort (map (\x -> Tuple x (keyOf w x)) [ t.a, t.b ]))
            Tuple _ right = keyFrom (Just w.head) both
            changed k v = puts t.a presentP
              [ Tuple "key" (fromObject (Object.insert k v (fromMaybe Object.empty (toObject right)))) ]
              w
            sized n = changed "copies" $ fromArray $ map
              ( \x -> fromObject
                  ( Object.insert "copy" (fromString (zeros n))
                      (fromMaybe Object.empty (toObject x))
                  )
              )
              both
          pure $ allOf
            [ Tuple "a later one" $ refuses "unknownRecipe" (changed "recipe" (recipeJ "x25519-ml-kem-768" 2.0))
            , Tuple "none" $ refuses "unknownRecipe" (changed "recipe" (recipeJ "x25519-ml-kem-768" 0.0))
            , Tuple "another name" $ refuses "unknownRecipe" (changed "recipe" (recipeJ "x25519" 1.0))
            , Tuple "one lock only" $ unreadable (sized 107)
            , Tuple "a byte short" $ unreadable (sized 1556)
            , Tuple "a byte more" $ unreadable (sized 1559)
            ]
      , property "who left has no copy, and the next action brings a key" 5 $ team \t ->
          let
            gone = votes t (obj [ Tuple "t" (fromString "remove"), Tuple "member" (fromString t.b) ]) (two t)
          in
            [ Tuple "the old key" $ refuses "keyNeeded" (puts t.a presentP [ content ] gone)
            , Tuple "still for both" $ refuses "keyNotForThem" (puts t.a presentP [ keyFor gone [ t.a, t.b ] ] gone)
            , Tuple "a new one" $ map (map Array.length) (heldBy (puts t.a presentP [ keyFor gone [ t.a ] ] gone)) === Right (Just 1)
            ]
      ]
  , check "locked-group/rules" "the version of the application's rules is voted, and never goes back"
      [ property "forth and back" 5 $ team \t ->
          let
            w = votes t (configureM (versionJ 2.0)) (two t)
            versionOf = map (_.rulesVersion <<< _.config <<< _.state <<< viewRecord) <<< replayed
          in
            [ Tuple "voted" $ versionOf w === Right (BigInt.fromInt 2)
            , Tuple "before" $ versionOf (two t) === Right (BigInt.fromInt 1)
            , Tuple "back" $ refuses "olderRules" (puts t.a (proposeP (configureM (configJ 1000000000.0 600.0))) [] w)
            , Tuple "the first, written out" $ unreadable (puts t.a (proposeP (configureM (versionJ 1.0))) [] w)
            ]
      ]
  , check "locked-group/wire" "only the one way of writing it is read"
      [ property "each wrong in one place" 5 $ team \t ->
          let
            w = two t
            wrong carried = unreadable (puts t.a presentP carried w)
            both = map copy (Array.sort (map (\x -> Tuple x (keyOf w x)) [ t.a, t.b ]))
            Tuple _ right = keyFrom (Just w.head) both
            with k v = Tuple "key" (fromObject (Object.insert k v (fromMaybe Object.empty (toObject right))))
          in
            [ Tuple "content that is no text" $ wrong [ Tuple "locked" (fromNumber 1.0) ]
            , Tuple "one character left over" $ wrong [ Tuple "locked" (fromString (zeros 41)) ]
            , Tuple "bits left over" $ wrong [ Tuple "locked" (fromString (zeros 41 <> "B")) ]
            , Tuple "another alphabet" $ wrong [ Tuple "locked" (fromString (zeros 39 <> "+")) ]
            , Tuple "padding" $ wrong [ Tuple "locked" (fromString (zeros 38 <> "==")) ]
            , Tuple "copies in another order" $ wrong [ with "copies" (fromArray (Array.reverse both)) ]
            , Tuple "one copy twice" $ wrong [ with "copies" (fromArray (Array.take 1 both <> both)) ]
            , Tuple "a short fingerprint" $ wrong [ with "print" (fromString (zeros 42)) ]
            , Tuple "one more field" $ wrong [ with "more" jsonNull ]
            , Tuple "a field with another name" $ wrong [ Tuple "secret" jsonNull ]
            , Tuple "and the right one is read" $ case replayed (puts t.a presentP [ Tuple "key" right, content ] w) of
                Right _ -> Success
                Left r -> Failed (show r)
            ]
      ]
  ]
