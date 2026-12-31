{-# LANGUAGE NamedFieldPuns #-}

{- |
Module      : ServerFixtures
Description : A running server and a reader who signs in to it
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

What the HTTP specs share. The text a reader signs is written out here
and not taken from the library, so that the specs hold the server to
the documented form.
-}
module ServerFixtures
    ( Srv (..)
    , request
    , requestWith
    , serverName
    , testAccess
    , withServer
    , serving
    , hostName
    , proofText
    , challenge
    , proofBody
    , postSession
    , signIn
    , bearer
    , getAs
    , getSigned
    , storedKel
    , withoutSaid
    ) where

import Data.Aeson (Value (..), decode, encode, object, (.=))
import Data.Aeson.Encoding (encodingToLazyByteString)
import Data.Aeson.Encoding qualified as Encoding
import Data.Aeson.KeyMap qualified as KM
import Data.ByteString (ByteString)
import Data.ByteString.Char8 qualified as BS8
import Data.ByteString.Lazy qualified as LBS
import Data.Maybe (fromMaybe)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import GroupFixtures (testTime)
import KelGroups.Access
    ( Access
    , defaultLimits
    , newAccess
    )
import KelGroups.Kel (MemberKel, kelEvents)
import KelGroups.Kel.Codec (encodeSignedEvent)
import KelGroups.Kel.Store (MemberKels, lookupMemberKel)
import KelGroups.Server (kelApp)
import Keri.Cesr.DerivationCode (DerivationCode (..))
import Keri.Cesr.Encode qualified as Cesr
import Keri.Cesr.Primitive (Primitive (..))
import Keri.Crypto.Ed25519 qualified as Ed25519
import MemberKelFixtures (Chain (..), KeySet (..))
import MemberKelStoreSpec (withDb, withKels)
import Network.HTTP.Client qualified as HC
import Network.HTTP.Types (Header, statusCode)
import Network.Wai.Handler.Warp qualified as Warp

-- | A running server on a fresh database.
data Srv = Srv
    { srvPort :: Warp.Port
    , srvMgr :: HC.Manager
    , srvStored :: Text -> IO (Maybe MemberKel)
    }

-- | The test server answers to its loopback address, on any port.
serverName :: Text -> Bool
serverName = T.isPrefixOf "127.0.0.1:"

-- | A memory of readers at the test clock.
testAccess :: IO Access
testAccess = newAccess defaultLimits serverName (pure testTime)

-- | A server on a fresh database with no static files.
withServer :: (Srv -> IO a) -> IO a
withServer act = withDb $ \path -> withKels path (`serving` act)

-- | A server on what is stored here.
serving :: MemberKels s -> (Srv -> IO a) -> IO a
serving kels act = do
    mgr <- HC.newManager HC.defaultManagerSettings
    access <- testAccess
    Warp.testWithApplication
        (pure (kelApp access kels Nothing))
        ( \port ->
            act
                Srv{srvPort = port, srvMgr = mgr, srvStored = lookupMemberKel kels}
        )

-- | A request with these headers besides the content type.
requestWith
    :: Srv
    -> [Header]
    -> String
    -> String
    -> Maybe LBS.ByteString
    -> IO (Int, Value)
requestWith srv headers method path body = do
    req0 <-
        HC.parseRequest $
            "http://127.0.0.1:" <> show (srvPort srv) <> path
    let req =
            req0
                { HC.method = BS8.pack method
                , HC.requestBody =
                    HC.RequestBodyLBS (fromMaybe "" body)
                , HC.requestHeaders =
                    ("Content-Type", "application/json") : headers
                }
    resp <- HC.httpLbs req (srvMgr srv)
    pure
        ( statusCode (HC.responseStatus resp)
        , fromMaybe Null (decode (HC.responseBody resp))
        )

-- | An answer but for what the server signs of it.
withoutSaid :: Value -> Value
withoutSaid = \case
    Object o -> Object (KM.delete "said" o)
    v -> v

-- | A request of nobody in particular.
request
    :: Srv -> String -> String -> Maybe LBS.ByteString -> IO (Int, Value)
request srv = requestWith srv []

-- | The host name requests to the test server carry.
hostName :: Srv -> Text
hostName srv = "127.0.0.1:" <> T.pack (show (srvPort srv))

-- | What a reader signs: purpose, host, reader and challenge.
proofText :: Text -> Text -> Text -> ByteString
proofText host reader c =
    TE.encodeUtf8 $
        T.intercalate "\n" ["kelgroups read", host, reader, c]

-- | A fresh challenge.
challenge :: Srv -> IO Text
challenge srv = do
    r <- request srv "POST" "/challenges" Nothing
    case r of
        (200, Object o)
            | Just (String c) <- KM.lookup "challenge" o -> pure c
        other -> fail ("no challenge: " <> show other)

-- | The body of @POST /sessions@, the text signed with this key.
proofBody :: Ed25519.KeyPair -> Text -> Text -> ByteString -> Value
proofBody kp reader c text =
    object
        [ "reader" .= reader
        , "challenge" .= c
        , "signature"
            .= Cesr.encode
                Primitive{code = Ed25519Sig, raw = Ed25519.sign kp text}
        ]

postSession :: Srv -> [Header] -> Value -> IO (Int, Value)
postSession srv headers =
    requestWith srv headers "POST" "/sessions" . Just . encode

-- | Sign in as an identity with the first of its current keys.
signIn :: Srv -> Chain -> IO Text
signIn srv Chain{chPrefix, chCurrent} = do
    kp <- case ksPairs chCurrent of
        k : _ -> pure k
        [] -> fail "no key"
    c <- challenge srv
    r <-
        postSession srv [] $
            proofBody kp chPrefix c (proofText (hostName srv) chPrefix c)
    case r of
        (200, Object o)
            | Just (String s) <- KM.lookup "session" o -> pure s
        other -> fail ("no session: " <> show other)

-- | The header a session is sent back in.
bearer :: Text -> Header
bearer s = ("Authorization", "Bearer " <> TE.encodeUtf8 s)

-- | A GET with a session.
getAs :: Srv -> Text -> String -> IO (Int, Value)
getAs srv s path = requestWith srv [bearer s] "GET" path Nothing

-- | A GET by this identity, signing in first.
getSigned :: Srv -> Chain -> String -> IO (Int, Value)
getSigned srv who path = signIn srv who >>= \s -> getAs srv s path

{- | What the store holds for a prefix, in the shape the read endpoint
answers, to see what was stored without being allowed to read it.
-}
storedKel :: Srv -> Text -> IO (Int, Value)
storedKel srv pfx = do
    found <- srvStored srv pfx
    pure $ case found of
        Nothing ->
            ( 404
            , object
                [ "error" .= ("unhosted" :: Text)
                , "detail" .= ("Unhosted" :: Text)
                ]
            )
        Just kel ->
            ( 200
            , fromMaybe Null . decode . encodingToLazyByteString $
                Encoding.list encodeSignedEvent (kelEvents kel)
            )
