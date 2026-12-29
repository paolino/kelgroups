{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE NamedFieldPuns #-}

{- |
Module      : KelGroups.Access
Description : Challenges and sessions of readers
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

What the server keeps about readers, in memory only: restarting it
forgets everything.

A challenge opens at most one session, and only before
'challengeSeconds' have passed. A session is a random token that
stands for one identity with the keys it signed in with, for at most
'sessionSeconds'. Whether that identity still has those keys, and what
it may read, is for the server to check at every read.

Anybody can ask for a challenge, as fast as they like, so none is kept:
a challenge says itself until when it holds, under a code only this
server can make. Only those that opened a session are remembered, until
they are over.

Anybody can make identities and sign in, so sessions are bounded: when a
bound is reached the oldest is dropped to make room. Members of the
groups here have a room of their own, which nobody else can fill.
-}
module KelGroups.Access
    ( Access
    , Limits (..)
    , defaultLimits
    , newAccess
    , ownName
    , issueChallenge
    , standingChallenge
    , redeemChallenge
    , Reader (..)
    , openSession
    , sessionReader
    ) where

import Control.Monad (guard)
import Crypto.Hash.Algorithms (SHA256)
import Crypto.MAC.HMAC (HMAC, hmac)
import Crypto.Random (getRandomBytes)
import Data.ByteArray (constEq, convert)
import Data.ByteArray.Encoding
    ( Base (Base16)
    , convertFromBase
    , convertToBase
    )
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.Foldable (minimumBy)
import Data.IORef (IORef, atomicModifyIORef', newIORef, readIORef)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Ord (comparing)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text.Encoding qualified as TE

-- | How long challenges and sessions live, and how many are kept.
data Limits = Limits
    { challengeSeconds :: Integer
    , sessionSeconds :: Integer
    , heldSessions :: Int
    -- ^ sessions of all members of groups here together
    , heldStrangers :: Int
    -- ^ sessions of everybody else together
    , heldPerReader :: Int
    -- ^ sessions of one identity
    }
    deriving stock (Show, Eq)

{- | A challenge lives one minute and a session one hour; 4096 sessions
of members and 1024 of others are kept, 16 of one identity.
-}
defaultLimits :: Limits
defaultLimits =
    Limits
        { challengeSeconds = 60
        , sessionSeconds = 3600
        , heldSessions = 4096
        , heldStrangers = 1024
        , heldPerReader = 16
        }

-- | Who a session stands for.
data Reader = Reader
    { readerPrefix :: Text
    , readerKeys :: ([Text], Int)
    -- ^ the keys and threshold the identity had when it signed in
    , readerMember :: Bool
    -- ^ whether it was a member of its group here when it signed in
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
    , used :: Set ByteString
    {- ^ challenges that opened a session: their first bytes are their end,
    so they are in the order in which they are over
    -}
    , latest :: Integer
    {- ^ the latest time at which one was used: a clock that is put back
    makes none good again that was dropped as over
    -}
    , sessions :: Map Text (Held Reader)
    }

-- | The server's memory of readers.
data Access = Access
    { limits :: Limits
    , names :: Text -> Bool
    , clock :: IO Integer
    , secret :: ByteString
    -- ^ what challenges are made with, drawn when the server starts
    , kept :: IORef Kept
    }

{- | An empty memory. The predicate says which host names, with their
port when they have one and in lower case, are this server's own; the
clock gives the time in seconds.
-}
newAccess :: Limits -> (Text -> Bool) -> IO Integer -> IO Access
newAccess limits names clock = do
    kept <- newIORef (Kept 0 Set.empty 0 Map.empty)
    secret <- getRandomBytes 32
    pure Access{limits, names, clock, secret, kept}

-- | Whether this is one of the server's own host names.
ownName :: Access -> Text -> Bool
ownName = names

{- | A new challenge: 5 bytes for its end, 11 at random, and 16 of the code
that shows it was made here. Its end goes by the time redemptions go by, the
latest one used at: after a clock that was ahead is put right, the new ones would
be over at once.
-}
issueChallenge :: Access -> IO Text
issueChallenge Access{limits, clock, secret, kept} = do
    now <- max <$> clock <*> (latest <$> readIORef kept)
    random <- getRandomBytes 11
    let said = endBytes (now + challengeSeconds limits) <> random
    pure (hexadecimal (said <> codeOf secret said))

-- | Whether a challenge was made here, is in time and opened no session yet.
standingChallenge :: Access -> Text -> IO Bool
standingChallenge access@Access{kept} c =
    madeHere access c >>= \case
        Nothing -> pure False
        Just raw ->
            atomicModifyIORef' kept $ \k -> (k, not (Set.member raw (used k)))

{- | Use a challenge up, once the proof is found good: whether it was made
here, is in time and opened no session yet. A second redemption of the same
one answers 'False'.
-}
redeemChallenge :: Access -> Text -> IO Bool
redeemChallenge access@Access{clock, kept} c =
    madeHere access c >>= \case
        Nothing -> pure False
        Just raw -> do
            now <- clock
            atomicModifyIORef' kept $ \k ->
                -- What is dropped as over and what is refused as over go by
                -- one time, so nothing dropped is ever taken again. Those
                -- that end in this very second are over
                let at = max now (latest k)
                    standing = snd (Set.split (endBytes (at + 1)) (used k))
                    good = BS.take 5 raw > endBytes at && not (Set.member raw standing)
                in  ( k
                        { used = if good then Set.insert raw standing else standing
                        , latest = at
                        }
                    , good
                    )

-- | The bytes of a challenge that this server made and that is in time.
madeHere :: Access -> Text -> IO (Maybe ByteString)
madeHere Access{clock, secret} c = do
    now <- clock
    pure $ do
        raw <-
            either (const Nothing) Just $
                convertFromBase Base16 (TE.encodeUtf8 c)
                :: Maybe ByteString
        let (said, code) = BS.splitAt 16 raw
        guard (hexadecimal raw == c)
        guard (BS.length raw == 32 && constEq code (codeOf secret said))
        raw <$ guard (BS.take 5 said > endBytes now)

-- | A time in seconds, so that later times are greater.
endBytes :: Integer -> ByteString
endBytes t = BS.pack [fromInteger (t `div` 256 ^ i) | i <- [4, 3 .. 0 :: Int]]

codeOf :: ByteString -> ByteString -> ByteString
codeOf secret said =
    BS.take 16 (convert (hmac secret said :: HMAC SHA256))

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
            (beside, apart) =
                Map.partition
                    ((== readerMember reader) . readerMember . held)
                    (roomFor now (heldPerReader limits) mine <> others)
            most
                | readerMember reader = heldSessions limits
                | otherwise = heldStrangers limits
            room = roomFor now most beside <> apart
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
randomText = hexadecimal <$> getRandomBytes 32

hexadecimal :: ByteString -> Text
hexadecimal = TE.decodeUtf8 . convertToBase Base16
