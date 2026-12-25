{- |
Module      : KelGroups.X25519
Description : What two X25519 keys agree on
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

The function of crypton, called with the result it has. Its own module,
"Crypto.PubKey.Curve25519", calls it as if it had none: on most machines that
is harmless, and in WebAssembly the program stops there.
-}
module KelGroups.X25519
    ( agree
    , publicOf
    ) where

import Control.Monad (void)
import Data.ByteString (ByteString)
import Data.ByteString qualified as B
import Data.ByteString.Internal qualified as BI
import Data.ByteString.Unsafe (unsafeUseAsCString)
import Data.Word (Word8)
import Foreign.C (CChar, CInt (CInt))
import Foreign.Ptr (Ptr)

foreign import ccall unsafe "crypton_curve25519_donna"
    donna :: Ptr Word8 -> Ptr CChar -> Ptr CChar -> IO CInt

-- | A secret and somebody's public key; nothing if one is not of 32 bytes.
agree :: ByteString -> ByteString -> Maybe ByteString
agree secret public
    | B.length secret == 32 && B.length public == 32 =
        Just . BI.unsafeCreate 32 $ \out ->
            unsafeUseAsCString secret $ \s ->
                unsafeUseAsCString public $ \p ->
                    void (donna out s p)
    | otherwise = Nothing

-- | The public key of a secret.
publicOf :: ByteString -> Maybe ByteString
publicOf secret = agree secret (B.cons 9 (B.replicate 31 0))
