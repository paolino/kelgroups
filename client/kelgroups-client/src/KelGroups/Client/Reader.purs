-- | Signing in to read. The server answers a group only to a current
-- | member: the client asks for a challenge, signs
-- |
-- |     kelgroups read
-- |     <host name of the address, with its port when it has one>
-- |     <the reader's identifier>
-- |     <the challenge>
-- |
-- | and reads with the session it gets back. It builds that text itself
-- | and takes the host name from the address it was given, never from an
-- | answer, so it signs nothing a server chose but the challenge, which
-- | must be plain hexadecimal. A session the server no longer takes is
-- | replaced once; a refusal is the answer of the read.
module KelGroups.Client.Reader
  ( Reader
  , Call
  , Http
  , newReader
  , newReaderOver
  , fetchHttp
  , readerGet
  , readerPost
  , hostOf
  ) where

import Prelude

import Data.Argonaut.Core (fromObject, fromString, stringify, toObject, toString)
import Data.Argonaut.Parser (jsonParser)
import Data.Array as Array
import Data.Either (Either(..))
import Data.Maybe (Maybe(..))
import Data.String.CodeUnits (toCharArray)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Aff (Aff, throwError)
import Effect.Class (liftEffect)
import Effect.Exception (error)
import Effect.Ref (Ref)
import Effect.Ref as Ref
import FFI.Fetch as Fetch
import FFI.TextEncoder (encodeUtf8)
import FFI.TweetNaCl as NaCl
import Foreign.Object as Object
import KelGroups.Client.Group (Signer)
import Keri.Cesr.DerivationCode (DerivationCode(..))
import Keri.Cesr.Encode as Cesr

-- | A request: with `session`, it carries it as
-- | `Authorization: Bearer <session>`.
type Call = { method :: String, url :: String, session :: Maybe String, body :: String }

-- | How requests are sent. A request without an answer is an error of
-- | the `Aff`.
type Http = Call -> Aff { status :: Int, body :: String }

type Answer = { status :: Int, body :: String }

-- | A member reading one server: their key and the session they hold.
newtype Reader = Reader
  { http :: Http
  , base :: String
  , host :: String
  , signer :: Signer
  , session :: Ref (Maybe String)
  }

-- | The host name of an address, in lower case, with its port unless it
-- | is the usual one of its scheme. An empty or relative address is the
-- | page's own.
foreign import hostOf :: String -> Effect String

-- | A reader of the server at `base` (empty for the page's own origin),
-- | over `fetch`.
newReader :: String -> Signer -> Effect Reader
newReader base signer = do
  host <- hostOf base
  newReaderOver fetchHttp { base, host } signer

-- | A reader over its own way of sending requests, signing for `host`.
newReaderOver :: Http -> { base :: String, host :: String } -> Signer -> Effect Reader
newReaderOver http { base, host } signer = do
  session <- Ref.new Nothing
  pure (Reader { http, base, host, signer, session })

-- | Requests over `fetch`.
fetchHttp :: Http
fetchHttp c = case c.session of
  Nothing -> Fetch.fetch c.url { method: c.method, body: c.body }
  Just s -> Fetch.fetchBearer s c.url { method: c.method, body: c.body }

-- | `GET` a path as this member, signing in first when needed.
readerGet :: Reader -> String -> Aff Answer
readerGet reader@(Reader r) path = withSession reader \held -> do
  answer <- get held
  if answer.status /= 401 then pure answer
  else do
    liftEffect (Ref.write Nothing r.session)
    withSession reader get
  where
  get s = r.http { method: "GET", url: r.base <> path, session: Just s, body: "" }

-- | `POST` to a path: what is posted carries its own signature.
readerPost :: Reader -> String -> String -> Aff Answer
readerPost (Reader r) path body =
  r.http { method: "POST", url: r.base <> path, session: Nothing, body }

withSession :: Reader -> (String -> Aff Answer) -> Aff Answer
withSession reader@(Reader r) use = liftEffect (Ref.read r.session) >>= case _ of
  Just s -> use s
  Nothing -> signIn reader >>= case _ of
    Left refusal -> pure refusal
    Right s -> use s

-- | A new session, or the server's refusal.
signIn :: Reader -> Aff (Either Answer String)
signIn reader@(Reader r) = do
  asked <- readerPost reader "/challenges" ""
  if asked.status /= 200 then pure (Left asked)
  else case field "challenge" asked.body of
    Just challenge | isHex challenge -> do
      opened <- readerPost reader "/sessions" (proof challenge)
      if opened.status /= 200 then pure (Left opened)
      else case field "session" opened.body of
        Just s | s /= "" -> do
          liftEffect (Ref.write (Just s) r.session)
          pure (Right s)
        _ -> throwError (error "the server's answer holds no session")
    _ -> throwError (error "the server's challenge is not a challenge: not signed")
  where
  proof challenge = stringify $ fromObject $ Object.fromFoldable
    [ Tuple "reader" (fromString r.signer.prefix)
    , Tuple "challenge" (fromString challenge)
    , Tuple "signature" (fromString (sign challenge))
    ]
  sign challenge = Cesr.encode
    { code: Ed25519Sig
    , raw: NaCl.sign (encodeUtf8 (text challenge)) r.signer.secretKey
    }
  text challenge =
    "kelgroups read\n" <> r.host <> "\n" <> r.signer.prefix <> "\n" <> challenge

isHex :: String -> Boolean
isHex s = s /= "" && Array.all (\c -> Array.elem c digits) (toCharArray s)
  where
  digits = toCharArray "0123456789abcdef"

field :: String -> String -> Maybe String
field k body = case jsonParser body of
  Right json -> toObject json >>= Object.lookup k >>= toString
  Left _ -> Nothing
