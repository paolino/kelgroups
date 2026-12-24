{- |
Module      : KelGroups.ReadProof
Description : What a reader signs to prove who they are
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

To read, a member signs a challenge of the server. The signed text is
four lines, joined by line feeds:

> kelgroups read
> <host name the request is sent to, with its port when it has one, in lower case>
> <the reader's identifier>
> <the challenge>

The first line is the purpose: the text is not a KERI event, and no
other signature of a member starts so. The host name is the one of the
address the reader uses, never one the server states, so that a
challenge passed on by another server signs nothing for this one.
-}
module KelGroups.ReadProof
    ( readProof
    ) where

import Data.ByteString (ByteString)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE

-- | The bytes to sign: host name, reader and challenge.
readProof :: Text -> Text -> Text -> ByteString
readProof host reader challenge =
    TE.encodeUtf8 $
        T.intercalate "\n" ["kelgroups read", host, reader, challenge]
