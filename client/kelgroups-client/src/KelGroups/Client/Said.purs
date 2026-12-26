-- | What a server says, signed: `KelGroups.Said` on the server, and Lean
-- | `KelGroups.Sovereign.Answers`. It says which action is the last of a
-- | group and how many there are, which is also its answer to an action it
-- | has recorded, and that it refused an action.
-- |
-- | Whoever keeps an answer can show it later. Two answers that one history
-- | cannot give (`clash`), or an answer and a history that denies it
-- | (`contradicts`), prove that the server told two people, or one person
-- | twice, different things. An answer counts when it is signed with the
-- | key the group accepts, in the history the reader has.
module KelGroups.Client.Said
  ( Answer(..)
  , answerText
  , readAnswer
  , Said
  , saidIn
  , holds
  , clash
  , contradicts
  ) where

import Prelude

import Control.Alternative (guard)
import Data.Argonaut.Core (Json, toObject, toString)
import Data.Array as Array
import Data.Either (hush)
import Data.Foldable (all)
import Data.Maybe (Maybe(..), fromMaybe)
import Data.String (Pattern(..), joinWith, split)
import Data.String.CodeUnits as CU
import Foreign.Object as Object
import JS.BigInt (BigInt)
import JS.BigInt as BigInt
import KelGroups.Client.Kel (Digest, Prefix)
import KelGroups.Client.ServerKey (ServerKey, serverKey, signedBy)

-- | Lean `Answer`.
data Answer
  -- | at this time the group has so many actions, and this is the last
  = Last { group :: Prefix, count :: BigInt, last :: Digest, at :: BigInt }
  -- | at this time this action is refused; `head` is the group's last
  -- | action, when the server tells it
  | Refusal { action :: Digest, head :: Maybe Digest, tip :: Digest, at :: BigInt }

derive instance eqAnswer :: Eq Answer

instance showAnswer :: Show Answer where
  show a = show (answerText a)

-- | The text to sign.
answerText :: Answer -> String
answerText = joinWith "\n" <<< case _ of
  Last a ->
    [ "kelgroups last", a.group, BigInt.toString a.count, a.last, BigInt.toString a.at ]
  Refusal a ->
    [ "kelgroups refused", a.action, fromMaybe "-" a.head, a.tip, BigInt.toString a.at ]

-- | The answer of a text, only when it is written as `answerText` does.
readAnswer :: String -> Maybe Answer
readAnswer t = do
  answer <- case split (Pattern "\n") t of
    [ "kelgroups last", group, n, last, s ] -> do
      count <- whole n
      at <- whole s
      pure (Last { group, count, last, at })
    [ "kelgroups refused", action, h, tip, s ] -> do
      at <- whole s
      pure (Refusal { action, head: if h == "-" then Nothing else Just h, tip, at })
    _ -> Nothing
  answer <$ guard (answerText answer == t)
  where
  whole d = do
    guard (d /= "" && CU.length d <= 15 && all (\c -> c >= '0' && c <= '9') (CU.toCharArray d))
    BigInt.fromString d

-- | Lean `Said`: an answer with the key it is signed with.
type Said = { key :: ServerKey, text :: String, signature :: String }

-- | What a server's answer carries under `said`, if anything.
saidIn :: Json -> Maybe Said
saidIn json = do
  o <- toObject json >>= Object.lookup "said" >>= toObject
  let text k = Object.lookup k o >>= toString
  key <- text "key" >>= hush <<< serverKey
  said <- text "text"
  signature <- text "signature"
  pure { key, text: said, signature }

-- | The answer, when the signature is one of its key.
holds :: Said -> Maybe Answer
holds s = do
  guard (signedBy s.key s.text s.signature)
  readAnswer s.text

-- | Lean `Answer.clash`: two answers one history cannot give, another action
-- | at the same place or fewer actions later on.
clash :: Answer -> Answer -> Boolean
clash = case _, _ of
  Last a, Last b -> a.group == b.group
    &&
      ( (a.count == b.count && a.last /= b.last)
          || (a.at < b.at && b.count < a.count)
          || (b.at < a.at && a.count < b.count)
      )
  _, _ -> false

-- | Lean `Answer.contradicts`: the history shown for this group, the digests
-- | of its actions with the first one first, has another action at the place
-- | the answer speaks of, or none.
contradicts :: Prefix -> Array Digest -> Answer -> Boolean
contradicts g shown = case _ of
  Last a -> a.group == g && (BigInt.toInt a.count >>= \n -> Array.index shown (n - 1)) /= Just a.last
  Refusal _ -> false
