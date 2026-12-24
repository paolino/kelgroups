{- |
Module      : KelGroups.Address
Description : Where a server is reached
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

The address of a server as the admins of a group vote it and as a
server is told its own: a host name, with a port when it is not the
usual one, and nothing else. One server has one spelling, so that two
addresses are the same when their texts are: lower case, no scheme, no
path, no final dot, and neither @:443@ nor @:80@.
-}
module KelGroups.Address
    ( Address
    , address
    , addressText
    ) where

import Data.Char (isAsciiLower, isDigit)
import Data.Text (Text)
import Data.Text qualified as T

-- | An address in its only spelling.
newtype Address = Address {addressText :: Text}
    deriving stock (Show, Eq, Ord)

-- | Read an address, or say what is wrong with it.
address :: Text -> Either Text Address
address t
    | "://" `T.isInfixOf` t = Left "leave out https:// and the like"
    | T.any (`elem` ("/?#@ " :: String)) t =
        Left "only the host name, with its port if it has one"
    | T.toLower t /= t = Left "write it in lower case"
    | T.length name > 253 || not (all label (T.splitOn "." name)) =
        Left "not a host name"
    | port `elem` [":443", ":80"] = Left "leave out the usual port"
    | not (T.null port) && not (portOk (T.drop 1 port)) =
        Left "not a port"
    | otherwise = Right (Address t)
  where
    (name, port) = T.breakOn ":" t
    label l =
        not (T.null l)
            && T.length l <= 63
            && T.all (\c -> isAsciiLower c || isDigit c || c == '-') l
            && T.take 1 l /= "-"
            && T.takeEnd 1 l /= "-"
    portOk p =
        not (T.null p)
            && T.length p <= 5
            && T.all isDigit p
            && T.take 1 p /= "0"
            && (read (T.unpack p) :: Int) <= 65535
