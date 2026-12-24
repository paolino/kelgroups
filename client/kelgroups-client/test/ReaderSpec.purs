-- | Signing in to read, against scripted answers: INV-44-SIGNIN/unit.
-- | What is signed is checked byte for byte with the reader's public key,
-- | so a change of the text, the host or the reader shows.
module Test.ReaderSpec (checks) where

import Prelude

import Data.Argonaut.Core (toObject, toString)
import Data.Argonaut.Parser (jsonParser)
import Data.Array as Array
import Data.Either (Either(..))
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Tuple (Tuple(..))
import Effect.Aff (Aff, attempt, throwError)
import Effect.Exception (error)
import Effect.Class (liftEffect)
import Effect.Ref as Ref
import FFI.TextEncoder (encodeUtf8)
import FFI.TweetNaCl as NaCl
import Foreign.Object as Object
import Keri.Cesr.DerivationCode (DerivationCode(..))
import Keri.Cesr.Encode as Cesr
import Test.Check (check, effectful)
import Test.Fixtures (genKeys, incept)
import Test.QuickCheck ((===))
import Test.QuickCheck.Gen (randomSampleOne)
import KelGroups.Client.Reader (Call, hostOf, newReaderOver, readerGet)
import Data.String.CodeUnits as SCU

type Answer = { status :: Int, body :: String }

challenge :: String
challenge = "00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff"

base :: String
base = "http://127.0.0.1:4321"

host :: String
host = "127.0.0.1:4321"

ok :: String -> Answer
ok body = { status: 200, body }

refused :: Int -> String -> Answer
refused status class_ = { status, body: "{\"error\":\"" <> class_ <> "\"}" }

-- | A server that answers challenges and sessions, numbering the
-- | sessions, and each read with what `reads` gives for its number.
scripted
  :: { asked :: String, sessions :: Int -> Answer, reads :: Int -> Answer }
  -> Aff { calls :: Aff (Array Call), http :: Call -> Aff Answer }
scripted script = do
  calls <- liftEffect (Ref.new [])
  opened <- liftEffect (Ref.new 0)
  read <- liftEffect (Ref.new 0)
  let
    next r = liftEffect (Ref.modify (_ + 1) r)
    http c = do
      liftEffect (Ref.modify_ (\cs -> Array.snoc cs c) calls)
      if c.url == base <> "/challenges" then pure (ok ("{\"challenge\":\"" <> script.asked <> "\"}"))
      else if c.url == base <> "/sessions" then script.sessions <$> next opened
      else script.reads <$> next read
  pure { calls: liftEffect (Ref.read calls), http }

numbered :: Int -> Answer
numbered n = ok ("{\"session\":\"s" <> show n <> "\"}")

field :: String -> String -> String
field k body = fromMaybe "" case jsonParser body of
  Right j -> toObject j >>= Object.lookup k >>= toString
  Left _ -> Nothing

paths :: Array Call -> Array (Tuple String (Maybe String))
paths = map \c -> Tuple (c.method <> " " <> SCU.drop (SCU.length base) c.url) c.session

checks :: Array (Aff Boolean)
checks =
  [ check "INV-44-SIGNIN/unit"
      "a reader signs the purpose, the host of the address it opened, itself and the challenge, and reads with the session"
      [ effectful "the first read signs in, the next reuses the session" do
          id <- liftEffect (randomSampleOne (incept <$> genKeys <*> genKeys))
          kp <- case Array.head id.current.pairs of
            Just k -> pure k
            Nothing -> throwError (error "no key")
          server <- scripted { asked: challenge, sessions: numbered, reads: const (ok "one") }
          r <- liftEffect (newReaderOver server.http { base, host } { prefix: id.prefix, secretKey: kp.secretKey })
          one <- readerGet r "/groups/g"
          _ <- readerGet r "/kel/p"
          calls <- server.calls
          let
            proof = fromMaybe "" (map _.body (Array.index calls 1))
            text = "kelgroups read\n" <> host <> "\n" <> id.prefix <> "\n" <> challenge
            expected = Cesr.encode { code: Ed25519Sig, raw: NaCl.sign (encodeUtf8 text) kp.secretKey }
          pure
            [ Tuple "the answer" (one.body === "one")
            , Tuple "the calls"
                ( paths calls ===
                    [ Tuple "POST /challenges" Nothing
                    , Tuple "POST /sessions" Nothing
                    , Tuple "GET /groups/g" (Just "s1")
                    , Tuple "GET /kel/p" (Just "s1")
                    ]
                )
            , Tuple "who" (field "reader" proof === id.prefix)
            , Tuple "which challenge" (field "challenge" proof === challenge)
            , Tuple "what is signed" (field "signature" proof === expected)
            ]
      , effectful "a session the server no longer takes is replaced once" do
          signer <- someone
          server <- scripted
            { asked: challenge
            , sessions: numbered
            , reads: \n -> if n == 1 then refused 401 "notSignedIn" else ok "two"
            }
          r <- liftEffect (newReaderOver server.http { base, host } signer)
          got <- readerGet r "/groups/g"
          calls <- server.calls
          pure
            [ Tuple "the answer" (got.body === "two")
            , Tuple "the second read carries the second session"
                (map _.session (Array.filter (\c -> c.method == "GET") calls) === [ Just "s1", Just "s2" ])
            ]
      , effectful "a read refused again is returned as it is" do
          signer <- someone
          server <- scripted { asked: challenge, sessions: numbered, reads: const (refused 401 "notSignedIn") }
          r <- liftEffect (newReaderOver server.http { base, host } signer)
          got <- readerGet r "/groups/g"
          calls <- server.calls
          pure
            [ Tuple "the refusal" (got === refused 401 "notSignedIn")
            , Tuple "two reads" (Array.length (Array.filter (\c -> c.method == "GET") calls) === 2)
            ]
      , effectful "a refused sign-in is the answer of the read, and nothing is read" do
          signer <- someone
          server <- scripted { asked: challenge, sessions: const (refused 401 "notProven"), reads: const (ok "x") }
          r <- liftEffect (newReaderOver server.http { base, host } signer)
          got <- readerGet r "/groups/g"
          calls <- server.calls
          pure
            [ Tuple "the refusal" (got === refused 401 "notProven")
            , Tuple "no read" (Array.length (Array.filter (\c -> c.method == "GET") calls) === 0)
            ]
      , effectful "bytes that are no challenge are not signed" do
          signer <- someone
          server <- scripted { asked: "approve\\nthis", sessions: numbered, reads: const (ok "x") }
          r <- liftEffect (newReaderOver server.http { base, host } signer)
          got <- attempt (readerGet r "/groups/g")
          calls <- server.calls
          pure
            [ Tuple "the read fails" (isLeft got === true)
            , Tuple "only the challenge was asked" (Array.length calls === 1)
            ]
      , effectful "the host is that of the address, with its port unless it is the usual one" do
          a <- liftEffect (hostOf "http://Groups.Example:8080/kg")
          b <- liftEffect (hostOf "http://groups.example:80")
          c <- liftEffect (hostOf "https://[::1]:3001")
          pure
            [ Tuple "port kept, lower case" (a === "groups.example:8080")
            , Tuple "usual port left out" (b === "groups.example")
            , Tuple "an address literal" (c === "[::1]:3001")
            ]
      ]
  ]
  where
  isLeft = case _ of
    Left _ -> true
    Right _ -> false
  someone = do
    id <- liftEffect (randomSampleOne (incept <$> genKeys <*> genKeys))
    kp <- case Array.head id.current.pairs of
      Just k -> pure k
      Nothing -> throwError (error "no key")
    pure { prefix: id.prefix, secretKey: kp.secretKey }
