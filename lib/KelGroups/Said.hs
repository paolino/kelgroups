{-# LANGUAGE NamedFieldPuns #-}

{- |
Module      : KelGroups.Said
Description : What a server says, signed
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

The Haskell counterpart of the Lean @KelGroups.Sovereign.Answers@. A server
says two things: which action is the last of a group and how many there are,
which is also its answer to an action it has recorded, and that it refused
an action. The signed text is lines joined by line feeds:

> kelgroups last
> <group>
> <how many actions>
> <digest of the last one>
> <time, in seconds>

> kelgroups refused
> <digest of the action>
> <digest of the last action of its group>
> <digest of the last event of its signer>
> <time, in seconds>

The first line is the purpose: no other signature of a server or of a member
starts so. A refusal says @-@ for the last action of a group when the server
does not tell it: there is no such group, or the signer is not in it.

What two such answers, or one and a history, prove is 'clash' and
'contradicts'. An answer counts when it is signed with the key the group
accepts, in the history the reader has.
-}
module KelGroups.Said
    ( Answer (..)
    , answerText
    , readAnswer
    , Said (..)
    , say
    , holds
    , clash
    , contradicts
    ) where

import Control.Monad (guard)
import Data.Char (isDigit)
import Data.Maybe (fromMaybe)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import KelGroups.ServerKey
    ( ServerKey
    , ServerSigner
    , signWith
    , signedBy
    , signerKey
    )

-- | Lean @Answer@.
data Answer
    = -- | At this time the group has so many actions, and this is the last
      Last
        {ofGroup :: Text, count :: Int, lastAction :: Text, at :: Integer}
    | -- | At this time this action is refused
      Refused
        { action :: Text
        , groupHead :: Maybe Text
        , signerTip :: Text
        , at :: Integer
        }
    deriving stock (Show, Eq)

-- | The text to sign.
answerText :: Answer -> Text
answerText = \case
    Last{ofGroup, count, lastAction, at} ->
        T.intercalate
            "\n"
            ["kelgroups last", ofGroup, number count, lastAction, number at]
    Refused{action, groupHead, signerTip, at} ->
        T.intercalate
            "\n"
            [ "kelgroups refused"
            , action
            , fromMaybe "-" groupHead
            , signerTip
            , number at
            ]

number :: (Show n) => n -> Text
number = T.pack . show

-- | The answer of a text, only when it is written as 'answerText' does.
readAnswer :: Text -> Maybe Answer
readAnswer t = do
    answer <- case T.splitOn "\n" t of
        ["kelgroups last", g, n, d, s] ->
            Last g <$> whole n <*> pure d <*> whole s
        ["kelgroups refused", a, h, p, s] ->
            Refused a (if h == "-" then Nothing else Just h) p <$> whole s
        _ -> Nothing
    answer <$ guard (answerText answer == t)
  where
    whole :: (Num n) => Text -> Maybe n
    whole d
        | T.null d || T.length d > 15 || not (T.all isDigit d) = Nothing
        | otherwise = Just (fromInteger (read (T.unpack d)))

-- | Lean @Said@: an answer with the key it is signed with.
data Said = Said
    { saidKey :: ServerKey
    , saidText :: Text
    , saidSignature :: Text
    }
    deriving stock (Show, Eq)

say :: ServerSigner -> Answer -> Said
say signer answer =
    Said
        { saidKey = signerKey signer
        , saidText = text
        , saidSignature = signWith signer (TE.encodeUtf8 text)
        }
  where
    text = answerText answer

-- | The answer, when the signature is one of its key.
holds :: Said -> Maybe Answer
holds Said{saidKey, saidText, saidSignature} = do
    guard (signedBy saidKey (TE.encodeUtf8 saidText) saidSignature)
    readAnswer saidText

{- | Lean @Answer.clash@: two answers one history cannot give, another action
at the same place or fewer actions later on.
-}
clash :: Answer -> Answer -> Bool
clash (Last g n d t) (Last g' n' d' t') =
    g == g'
        && ( (n == n' && d /= d')
                || (t < t' && n' < n)
                || (t' < t && n < n')
           )
clash _ _ = False

{- | Lean @Answer.contradicts@: the history shown for this group, the digests
of its actions with the first one first, has another action at the place the
answer speaks of, or none.
-}
contradicts :: Text -> [Text] -> Answer -> Bool
contradicts g shown = \case
    Last{ofGroup, count, lastAction} ->
        ofGroup == g && take 1 (drop (count - 1) shown) /= [lastAction]
    Refused{} -> False
