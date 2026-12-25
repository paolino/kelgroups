{- |
Module      : KelGroups.Locked
Description : The key of a group, and what is locked with it
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

What members write is locked with a key of the group that the server never
has. The key is in the history: each member finds a copy that only the key
they sign with opens. A new key comes with a copy for each member and with
the key before it, locked with the new one.

Every copy is made from the group's key by a fixed recipe, with nothing
random, so whoever opens theirs makes the others again and sees whether
they are right (Lean @Locked@). That is safe because the group's key is 32
random bytes, which nobody can guess and try. The recipe never fails: for a
key of a member nothing can be locked with, the copy is all zeros, or one
such member could keep the group from changing its key.

@KelGroups.Client.Locked@ is the same in the browser.
-}
module KelGroups.Locked
    ( GroupKey
    , groupKey
    , groupKeyBytes
    , Place (..)
    , fingerprint
    , copiesFor
    , openCopy
    , lockBefore
    , openBefore
    , lockContent
    , openContent
    ) where

import Control.Monad (guard)
import Crypto.Cipher.XSalsa qualified as XSalsa
import Crypto.Hash (SHA512 (SHA512), hashWith)
import Crypto.MAC.Poly1305 qualified as Poly1305
import Data.Bits (clearBit, shiftL, shiftR, (.&.))
import Data.ByteArray (constEq, convert)
import Data.ByteString (ByteString)
import Data.ByteString qualified as B
import Data.Maybe (fromMaybe)
import Data.Text (Text)
import Data.Text.Encoding qualified as TE
import KelGroups.X25519 (agree, publicOf)

-- | 32 random bytes, once.
newtype GroupKey = GroupKey {groupKeyBytes :: ByteString}
    deriving stock (Eq)

groupKey :: ByteString -> Maybe GroupKey
groupKey b = GroupKey b <$ guard (B.length b == 32)

{- | Where in which history something is locked: the group and the head the
action goes on from, empty for the first. What is moved elsewhere does not
open.
-}
data Place = Place {placeGroup :: Text, placeHead :: Text}
    deriving stock (Eq, Show)

-- | By which a key is recognised, and which tells nothing of it.
fingerprint :: Place -> GroupKey -> ByteString
fingerprint p (GroupKey k) = derive "kelgroups key name 1" [k, placed p]

{- | The copies for the members who sign with these Ed25519 public keys, 80
bytes each and in the same order. What each of them agrees on is agreed with
one key made for all, and the slowest step of the recipe is taken once for
all: a reader makes the copies of every key the group ever had.
-}
copiesFor :: Place -> GroupKey -> [ByteString] -> [ByteString]
copiesFor p (GroupKey k) = map (fromMaybe none . (>>= copy)) . montgomery
  where
    none = B.replicate 80 0
    once = derive "kelgroups key copy 1" [k, placed p]
    public = publicOf once
    copy theirs = do
        once' <- public
        shared <- agreed once theirs
        pure (once' <> box (copyKey shared once' theirs) noNonce k)

-- | With the seed of the key the member signs with.
openCopy :: ByteString -> ByteString -> Maybe GroupKey
openCopy seed copy = do
    guard (B.length seed == 32 && B.length copy == 80)
    let (once, locked) = B.splitAt 32 copy
    -- The Ed25519 secret scalar of the seed
    let own = B.take 32 (sha512 seed)
    mine <- publicOf own
    shared <- agreed own once
    unbox
        (copyKey shared once mine)
        noNonce
        locked
        >>= groupKey

copyKey :: ByteString -> ByteString -> ByteString -> ByteString
copyKey shared once theirs = derive "kelgroups copy box 1" [shared, once, theirs]

-- | The key before, locked with the new one: 48 bytes.
lockBefore :: Place -> GroupKey -> GroupKey -> ByteString
lockBefore p new (GroupKey before) = box (beforeKey p new) noNonce before

openBefore :: Place -> GroupKey -> ByteString -> Maybe GroupKey
openBefore p new locked = unbox (beforeKey p new) noNonce locked >>= groupKey

beforeKey :: Place -> GroupKey -> ByteString
beforeKey p (GroupKey k) = derive "kelgroups key before 1" [k, placed p]

{- | What a member writes, with 24 random bytes, new every time. Its length is
told only by steps of 256 bytes.
-}
lockContent
    :: Place
    -> GroupKey
    -> Text
    -> ByteString
    -> ByteString
    -> Maybe ByteString
lockContent p k who nonce text = do
    guard (B.length nonce == 24)
    pure (nonce <> box (contentKey p k who) nonce padded)
  where
    ended = B.snoc text 0x80
    padded = ended <> B.replicate (negate (B.length ended) `mod` 256) 0

openContent
    :: Place -> GroupKey -> Text -> ByteString -> Maybe ByteString
openContent p k who locked = do
    let (nonce, sealed) = B.splitAt 24 locked
    guard (B.length nonce == 24)
    padded <- unbox (contentKey p k who) nonce sealed
    guard (B.length padded `mod` 256 == 0)
    (text, 0x80) <- B.unsnoc (B.dropWhileEnd (== 0) padded)
    guard (B.length padded - B.length text <= 256)
    pure text

contentKey :: Place -> GroupKey -> Text -> ByteString
contentKey p (GroupKey k) who =
    derive "kelgroups content 1" [k, placed p, TE.encodeUtf8 who]

-- ----------------------------------------------------------
-- The pieces
-- ----------------------------------------------------------

placed :: Place -> ByteString
placed (Place g h) = joined [TE.encodeUtf8 g, TE.encodeUtf8 h]

-- | 32 bytes for one purpose; no two lists of parts are read alike.
derive :: ByteString -> [ByteString] -> ByteString
derive label parts = B.take 32 (sha512 (joined (label : parts)))

joined :: [ByteString] -> ByteString
joined = foldMap (\b -> long (B.length b) <> b)
  where
    long n = B.pack [fromIntegral (n `shiftR` s) | s <- [24, 16, 8, 0]]

sha512 :: ByteString -> ByteString
sha512 = convert . hashWith SHA512

-- | What two keys agree on, unless one of them agrees with everybody.
agreed :: ByteString -> ByteString -> Maybe ByteString
agreed own theirs = do
    shared <- agree own theirs
    shared <$ guard (B.any (/= 0) shared)

{- | The keys to agree with of who signs with these Ed25519 keys:
@u = (1 + y) / (1 - y)@.
-}
montgomery :: [ByteString] -> [Maybe ByteString]
montgomery signing = fill ys (inverses [below y | Just y <- ys])
  where
    ys = map (\b -> do y <- height b; y <$ guard (below y /= 0)) signing
    below y = (1 - y) `mod` prime
    fill (Just y : more) (i : is) =
        Just (bytes ((1 + y) * i `mod` prime)) : fill more is
    fill (_ : more) is = Nothing : fill more is
    fill [] _ = []
    height b = do
        guard (B.length b == 32)
        pure
            (little (B.init b <> B.singleton (B.last b `clearBit` 7)) `mod` prime)
    little = B.foldr' (\b n -> n `shiftL` 8 + fromIntegral b) 0
    bytes n = B.pack [fromIntegral (n `shiftR` (8 * i)) | i <- [0 .. 31]]

prime :: Integer
prime = 2 ^ (255 :: Int) - 19

{- | One over each of these, none of which is zero: of their product, which is
one power instead of one each, and back from there.
-}
inverses :: [Integer] -> [Integer]
inverses xs = snd (foldr back (power (last upTo) (prime - 2), []) (zip upTo xs))
  where
    upTo = scanl (\a x -> a * x `mod` prime) 1 xs
    back (before, x) (i, done) = (i * x `mod` prime, i * before `mod` prime : done)
    power :: Integer -> Integer -> Integer
    power b e
        | e == 0 = 1
        | e .&. 1 == 1 = b * half `mod` prime
        | otherwise = half
      where
        half = power (b * b `mod` prime) (e `shiftR` 1)

noNonce :: ByteString
noNonce = B.replicate 24 0

-- | NaCl's secretbox: XSalsa20 and Poly1305.
box :: ByteString -> ByteString -> ByteString -> ByteString
box k nonce text = tagOf one rest <> rest
  where
    (one, rest) = B.splitAt 32 (stream k nonce (B.replicate 32 0 <> text))

unbox :: ByteString -> ByteString -> ByteString -> Maybe ByteString
unbox k nonce sealed = do
    let (tag, rest) = B.splitAt 16 sealed
        (one, text) = B.splitAt 32 (stream k nonce (B.replicate 32 0 <> rest))
    guard (constEq tag (tagOf one rest))
    pure text

tagOf :: ByteString -> ByteString -> ByteString
tagOf one = convert . Poly1305.auth one

stream :: ByteString -> ByteString -> ByteString -> ByteString
stream k nonce = fst . XSalsa.combine (XSalsa.initialize 20 k nonce)
