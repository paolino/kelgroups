{- |
Module      : KelGroups.Locked
Description : The key of a group, and what is locked with it
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

What members write is locked with a key of the group that the server never
has. The key is in the history: each member finds a copy that only the secret
they sign with opens. A new key comes with a copy for each member and with
the key before it, locked with the new one.

A copy is behind two locks, X25519 and ML-KEM-768 (FIPS 203), and opens only
with both secrets, so whoever breaks one of the two alone reads nothing (Lean
@TwoLocks@). A member keeps nothing new: the X25519 secret is that of the key
they sign with, and the ML-KEM one is made from the same seed. What a copy
holds is the X25519 key made for all, 32 bytes, what ML-KEM seals for the
member, 1088, and the group's key in a box, 48, whose key is made of what
both locks give, of everything public in the copy, and of the group, the head
and the member it is for.

Every copy is made from the group's key by a fixed recipe, with nothing
random, so whoever opens theirs makes the others again and sees whether
they are right (Lean @Locked@). That is safe because the group's key is 32
random bytes, which nobody can guess and try. The recipe never fails: for
keys of a member nothing can be locked with, the copy is all zeros, or one
such member could keep the group from changing its key. It is never a copy
behind one lock.

@KelGroups.Client.Locked@ is the same in the browser.
-}
module KelGroups.Locked
    ( GroupKey
    , groupKey
    , groupKeyBytes
    , Place (..)
    , fingerprint
    , Recipe (..)
    , recipe
    , Keys (..)
    , quantumOf
    , isQuantumKey
    , copySize
    , copiesFor
    , openCopy
    , lockBefore
    , openBefore
    , lockContent
    , openContent
    , lockWhole
    , openWhole
    , checkedName
    ) where

import Control.Monad (guard)
import Crypto.Cipher.XSalsa qualified as XSalsa
import Crypto.Hash (SHA512 (SHA512), hashWith)
import Crypto.MAC.Poly1305 qualified as Poly1305
import Crypto.PubKey.ML_KEM
    ( Ciphertext
    , DecapsulationKey
    , EncapsulationKey
    , ML_KEM_768
    , decapsulate
    , decode
    , encapsulateWith
    , encode
    , generateWith
    )
import Data.Bits (clearBit, shiftL, shiftR, (.&.))
import Data.ByteArray (constEq, convert)
import Data.ByteString (ByteString)
import Data.ByteString qualified as B
import Data.Maybe (fromMaybe, isJust)
import Data.Proxy (Proxy (Proxy))
import Data.Text (Text)
import Data.Text.Encoding qualified as TE
import KelGroups.X25519 (agree, publicOf)
import Numeric.Natural (Natural)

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

{- | The name and number of the recipe by which copies are made. Every change
of key is written with them, and no program goes on from one it does not know.
-}
data Recipe = Recipe {recipeName :: Text, recipeNumber :: Natural}
    deriving stock (Eq, Show)

recipe :: Recipe
recipe = Recipe "x25519-ml-kem-768" 1

-- | The two public keys of a member.
data Keys = Keys
    { memberId :: Text
    -- ^ Who the copy is for
    , signingKey :: ByteString
    -- ^ Ed25519, 32 bytes
    , quantumKey :: ByteString
    -- ^ ML-KEM-768, 1184 bytes
    }
    deriving stock (Eq, Show)

kem :: Proxy ML_KEM_768
kem = Proxy

{- | The ML-KEM key of who signs with the key of this seed.
| Whether these bytes are an ML-KEM public key, by the check of FIPS 203.
-}
isQuantumKey :: ByteString -> Bool
isQuantumKey bytes =
    isJust (decode kem bytes :: Maybe (EncapsulationKey ML_KEM_768))

quantumPair
    :: ByteString
    -> Maybe (EncapsulationKey ML_KEM_768, DecapsulationKey ML_KEM_768)
quantumPair seed =
    generateWith
        kem
        (derive "kelgroups ml-kem d 1" [seed])
        (derive "kelgroups ml-kem z 1" [seed])

-- | The public half, to write with the member's signing key.
quantumOf :: ByteString -> ByteString
quantumOf = maybe B.empty (written . fst) . quantumPair
  where
    written :: EncapsulationKey ML_KEM_768 -> ByteString
    written = encode

-- | How many bytes a copy has.
copySize :: Int
copySize = 32 + 1088 + 48

{- | The copies for these members, 'copySize' bytes each and in the same
order. What each of them agrees on by X25519 is agreed with one key made for
all, and the slowest step of that is taken once for all: a reader makes the
copies of every key the group ever had.
-}
copiesFor :: Place -> GroupKey -> [Keys] -> [ByteString]
copiesFor p (GroupKey k) members =
    zipWith
        ( \Keys{memberId, quantumKey} m ->
            fromMaybe none (m >>= copy memberId quantumKey)
        )
        members
        (montgomery (map signingKey members))
  where
    none = B.replicate copySize 0
    once = derive "kelgroups key copy 2" [k, placed p]
    public = publicOf once
    copy who quantum curve = do
        once' <- public
        byCurve <- agreed once curve
        key <- decode kem quantum :: Maybe (EncapsulationKey ML_KEM_768)
        let coins = derive "kelgroups ml-kem coins 1" [k, placed p, quantum]
        (byKem, sealed) <- encapsulateWith key coins
        let sent = convert sealed
            boxed = copyKey p who byCurve (convert byKem) once' sent curve quantum
        pure (once' <> sent <> box boxed noNonce k)

{- | The copy made in this place for this member, with the seed of the key
they sign with.
-}
openCopy
    :: Place -> Text -> ByteString -> ByteString -> Maybe GroupKey
openCopy p who seed copy = do
    guard (B.length seed == 32 && B.length copy == copySize)
    let (once, rest) = B.splitAt 32 copy
        (sent, locked) = B.splitAt 1088 rest
    -- The Ed25519 secret scalar of the seed
    let own = B.take 32 (sha512 seed)
    mine <- publicOf own
    byCurve <- agreed own once
    (public, secret) <- quantumPair seed
    sealed <- decode kem sent :: Maybe (Ciphertext ML_KEM_768)
    let byKem = convert (decapsulate secret sealed)
        boxed = copyKey p who byCurve byKem once sent mine (encode public)
    unbox boxed noNonce locked >>= groupKey

{- | The key of a copy's box: what both locks give, all that is public in the
copy, and where and for whom it was made.
-}
copyKey
    :: Place
    -> Text
    -> ByteString
    -> ByteString
    -> ByteString
    -> ByteString
    -> ByteString
    -> ByteString
    -> ByteString
copyKey (Place g h) who byCurve byKem once sent curve quantum =
    derive
        "kelgroups copy box 2"
        [ byCurve
        , byKem
        , once
        , sent
        , curve
        , quantum
        , TE.encodeUtf8 g
        , TE.encodeUtf8 h
        , TE.encodeUtf8 who
        ]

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
    pure (nonce <> box (contentKey p k who) nonce (pad text))

pad :: ByteString -> ByteString
pad text = ended <> B.replicate (negate (B.length ended) `mod` 256) 0
  where
    ended = B.snoc text 0x80

unpad :: ByteString -> Maybe ByteString
unpad padded = do
    guard (B.length padded `mod` 256 == 0)
    (text, 0x80) <- B.unsnoc (B.dropWhileEnd (== 0) padded)
    guard (B.length padded - B.length text <= 256)
    pure text

openContent
    :: Place -> GroupKey -> Text -> ByteString -> Maybe ByteString
openContent p k who locked = do
    let (nonce, sealed) = B.splitAt 24 locked
    guard (B.length nonce == 24)
    unbox (contentKey p k who) nonce sealed >>= unpad

contentKey :: Place -> GroupKey -> Text -> ByteString
contentKey p (GroupKey k) who =
    derive "kelgroups content 1" [k, placed p, TE.encodeUtf8 who]

{- | What the application has come to, locked for the members in a checkpoint.
Nothing in it is random: whoever has the key and the history makes the same
bytes, so that all the admins sign for one checkpoint. The nonce is made of
the key and of what is locked, so two contents never have the same. The place
is that of the action after the checkpoint, and of what is locked here the key
of the box is another than that of any action.
-}
lockWhole :: Place -> GroupKey -> ByteString -> ByteString
lockWhole p k@(GroupKey raw) text =
    nonce <> box (wholeKey p k) nonce (pad text)
  where
    nonce =
        B.take
            24
            (derive "kelgroups checkpoint nonce 1" [raw, placed p, text])

openWhole :: Place -> GroupKey -> ByteString -> Maybe ByteString
openWhole p k locked = do
    let (nonce, sealed) = B.splitAt 24 locked
    guard (B.length nonce == 24)
    unbox (wholeKey p k) nonce sealed >>= unpad

wholeKey :: Place -> GroupKey -> ByteString
wholeKey p (GroupKey k) = derive "kelgroups checkpoint 1" [k, placed p]

{- | The name of a check, by all that it read. A name outlives the program
that made it: whoever changes what a change of key must be to be right,
without a new recipe number, changes the label here, or old names would stand
for the old check.
-}
checkedName :: [ByteString] -> ByteString
checkedName = derive "kelgroups checked change 1"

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
