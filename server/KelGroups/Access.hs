{-# LANGUAGE NamedFieldPuns #-}

{- |
Module      : KelGroups.Access
Description : Challenges and sessions of readers
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

What the server keeps about readers, in memory only: restarting it
forgets everything.

A challenge is random, is redeemed at most once and only before
'challengeSeconds' have passed. A session is a random token that
stands for one identity with the keys it signed in with, for at most
'sessionSeconds'. Whether that identity still has those keys, and what
it may read, is for the server to check at every read.

Anybody can ask for a challenge, and anybody can make identities and
sign in, so both are bounded: when a bound is reached the oldest entry
is dropped to make room.
-}
module KelGroups.Access
    ( Access
    , Limits (..)
    , defaultLimits
    , newAccess
    , ownName
    , issueChallenge
    , redeemChallenge
    , Reader (..)
    , openSession
    , sessionReader
    ) where

import Crypto.Random (getRandomBytes)
import Data.ByteArray.Encoding (Base (Base16), convertToBase)
import Data.ByteString (ByteString)
import Data.Foldable (minimumBy)
import Data.IORef (IORef, atomicModifyIORef', newIORef)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Ord (comparing)
import Data.Text (Text)
import Data.Text.Encoding qualified as TE

-- | How long challenges and sessions live, and how many are kept.
data Limits = Limits
    { challengeSeconds :: Integer
    , sessionSeconds :: Integer
    , heldChallenges :: Int
    -- ^ challenges waiting for an answer
    , heldSessions :: Int
    -- ^ sessions of all readers together
    , heldPerReader :: Int
    -- ^ sessions of one identity
    }
    deriving stock (Show, Eq)

{- | A challenge lives one minute and a session one hour; 1024
challenges and 4096 sessions are kept, 16 of one identity.
-}
defaultLimits :: Limits
defaultLimits =
    Limits
        { challengeSeconds = 60
        , sessionSeconds = 3600
        , heldChallenges = 1024
        , heldSessions = 4096
        , heldPerReader = 16
        }

-- | Who a session stands for.
data Reader = Reader
    { readerPrefix :: Text
    , readerKeys :: ([Text], Int)
    -- ^ the keys and threshold the identity had when it signed in
    }
    deriving stock (Show, Eq)

-- | An entry: when it was made, relative to the others, and its end.
data Held a = Held
    { age :: Int
    , ends :: Integer
    , held :: a
    }

data Kept = Kept
    { next :: Int
    , challenges :: Map Text (Held ())
    , sessions :: Map Text (Held Reader)
    }

-- | The server's memory of readers.
data Access = Access
    { limits :: Limits
    , names :: Text -> Bool
    , clock :: IO Integer
    , kept :: IORef Kept
    }

{- | An empty memory. The predicate says which host names, with their
port when they have one and in lower case, are this server's own; the
clock gives the time in seconds.
-}
newAccess :: Limits -> (Text -> Bool) -> IO Integer -> IO Access
newAccess limits names clock = do
    kept <- newIORef (Kept 0 Map.empty Map.empty)
    pure Access{limits, names, clock, kept}

-- | Whether this is one of the server's own host names.
ownName :: Access -> Text -> Bool
ownName = names

-- | A new challenge.
issueChallenge :: Access -> IO Text
issueChallenge Access{limits, clock, kept} = do
    c <- randomText
    now <- clock
    atomicModifyIORef' kept $ \k ->
        ( k
            { next = next k + 1
            , challenges =
                Map.insert
                    c
                    (Held (next k) (now + challengeSeconds limits) ())
                    (roomFor now (heldChallenges limits) (challenges k))
            }
        , c
        )

{- | Use a challenge up: whether it was waiting and still in time. A
second redemption of the same one answers 'False'.
-}
redeemChallenge :: Access -> Text -> IO Bool
redeemChallenge Access{clock, kept} c = do
    now <- clock
    atomicModifyIORef' kept $ \k ->
        ( k{challenges = Map.delete c (challenges k)}
        , maybe False ((> now) . ends) (Map.lookup c (challenges k))
        )

-- | A new session for a reader.
openSession :: Access -> Reader -> IO Text
openSession Access{limits, clock, kept} reader = do
    token <- randomText
    now <- clock
    atomicModifyIORef' kept $ \k ->
        let (mine, others) =
                Map.partition
                    ((== readerPrefix reader) . readerPrefix . held)
                    (sessions k)
            room =
                roomFor now (heldSessions limits) $
                    roomFor now (heldPerReader limits) mine <> others
        in  ( k
                { next = next k + 1
                , sessions =
                    Map.insert
                        token
                        (Held (next k) (now + sessionSeconds limits) reader)
                        room
                }
            , token
            )

-- | Who a session stands for, while it lasts.
sessionReader :: Access -> Text -> IO (Maybe Reader)
sessionReader Access{clock, kept} token = do
    now <- clock
    atomicModifyIORef' kept $ \k ->
        ( k
        , case Map.lookup token (sessions k) of
            Just h | ends h > now -> Just (held h)
            _ -> Nothing
        )

{- | Drop what has ended and then the oldest entries, until one more
fits under the bound.
-}
roomFor :: Integer -> Int -> Map Text (Held a) -> Map Text (Held a)
roomFor now bound = trim . Map.filter ((> now) . ends)
  where
    trim m
        | Map.null m || Map.size m < bound = m
        | otherwise = trim (Map.delete (oldest m) m)
    oldest = fst . minimumBy (comparing (age . snd)) . Map.toList

-- | 32 random bytes in hexadecimal.
randomText :: IO Text
randomText = do
    bytes <- getRandomBytes 32 :: IO ByteString
    pure (TE.decodeUtf8 (convertToBase Base16 bytes))
