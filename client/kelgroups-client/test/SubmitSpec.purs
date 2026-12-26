-- | What became of a posted action, against the stand-in server:
-- | INV-44-OUTCOME/unit. The server's admission is a yes; after anything
-- | else the signer's own history says whether the action was taken, so
-- | that no answer on the way can make a recorded action look refused.
module Test.SubmitSpec (checks) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Traversable (for)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Aff (Aff, throwError)
import Effect.Class (liftEffect)
import Effect.Exception (error)
import Effect.Ref as Ref
import JS.BigInt (BigInt)
import KelGroups.Client.Group (GroupView, Payload(..), Signer, viewRecord)
import KelGroups.Client.Kel (SyncRefusal(..), decodeSignedEvent, kelSn)
import KelGroups.Client.Exact (parseExact)
import KelGroups.Client.Sync (Response, Submission(..), Transport, act, sync, taken)
import Keri.Event (eventDigest)
import Test.Check (check, effectful)
import Test.FakeServer (Fake, fakeCalls, fakeTransport, loseAnswers, newFake)
import Test.Fixtures (testTime)
import Test.QuickCheck (Result(..), (===))
import Test.QuickCheck.Gen (randomSampleOne)
import Test.World as W

clock :: Effect BigInt
clock = pure testTime

type Setting =
  { fake :: Fake
  , tr :: Transport
  , view :: GroupView
  , signer :: Signer
  }

-- | A team on the stand-in, and member b's view and key.
setUp :: Aff Setting
setUp = do
  t <- liftEffect (randomSampleOne W.genTeam)
  fake <- liftEffect (newFake t.world.group t.world.head (W.kels t.world))
  let tr = fakeTransport fake
  view <- sync tr t.world.group Nothing >>= case _ of
    Right v -> pure v
    Left r -> throwError (error ("sync refused: " <> show r))
  signer <- case W.signerOf t.b t.world of
    Just s -> pure s
    Nothing -> throwError (error "no signer key")
  pure { fake, tr, view, signer }

-- | The admission of the first action posted to the stand-in.
admission :: Setting -> Aff Submission
admission s = do
  calls <- liftEffect (fakeCalls s.fake)
  head <- case Array.head calls.posts of
    Just body -> case parseExact body >>= decodeSignedEvent of
      Right se -> pure (eventDigest se.event)
      Left e -> throwError (error e)
    Nothing -> throwError (error "nothing posted")
  own <- case Map.lookup s.signer.prefix (viewRecord s.view).kels of
    Just kel -> pure kel
    Nothing -> throwError (error "no own history")
  pure $ Admitted
    { group: (viewRecord s.view).group, head, prefix: s.signer.prefix, sn: kelSn own + 1, said: Nothing }

-- | The action reaches the server, and this comes back instead of its
-- | answer.
instead :: Response -> Transport -> Transport
instead answer t = t
  { postAction = \body -> do
      _ <- t.postAction body
      pure answer
  }

-- | The action never reaches the server, and this comes back.
never :: Response -> Transport -> Transport
never answer t = t { postAction = \_ -> pure answer }

-- | The signer's own history cannot be read.
blind :: Transport -> Transport
blind t = t { getOwnKel = \_ -> pure { status: 502, body: "" } }

refusalBody :: String -> String
refusalBody class_ = "{\"error\":\"" <> class_ <> "\",\"detail\":\"refused\"}"

-- | Answers that are not the admission of the posted action, those that
-- | look like the server's refusals among them.
others :: Array Response
others =
  [ { status: 403, body: refusalBody "notAMember" }
  , { status: 409, body: refusalBody "prevNotHead" }
  , { status: 422, body: refusalBody "timeAhead" }
  , { status: 502, body: "" }
  , { status: 504, body: "<html>Gateway Timeout</html>" }
  , { status: 200, body: "" }
  , { status: 200, body: "{\"group\":\"g\",\"head\":\"Eother\",\"prefix\":\"p\",\"sn\":1}" }
  ]

checks :: Array (Aff Boolean)
checks =
  [ check "INV-44-OUTCOME/unit"
      "a yes is the server's admission; after anything else the signer's own history decides"
      [ effectful "the admission is believed without reading" do
          s <- setUp
          reads <- liftEffect (Ref.new 0)
          let
            counted = s.tr
              { getOwnKel = \p -> do
                  liftEffect (Ref.modify_ (_ + 1) reads)
                  s.tr.getOwnKel p
              }
          r <- act clock counted s.signer s.view Leave
          yes <- admission s
          n <- liftEffect (Ref.read reads)
          pure [ Tuple "admitted" (r === Right yes), Tuple "nothing read" (n === 0) ]
      , effectful "taken, whatever came back" do
          for others \answer -> do
            s <- setUp
            r <- act clock (instead answer s.tr) s.signer s.view Leave
            yes <- admission s
            calls <- liftEffect (fakeCalls s.fake)
            pure $ Tuple ("after " <> show answer)
              (Tuple r (Array.length calls.posts) === Tuple (Right yes) 1)
      , effectful "taken, any action, not the leave alone" do
          s <- setUp
          r <- act clock (instead { status: 403, body: refusalBody "notAMember" } s.tr) s.signer s.view Present
          yes <- admission s
          pure [ Tuple "admitted" (r === Right yes) ]
      , effectful "taken, every answer lost" do
          s <- setUp
          liftEffect (loseAnswers s.fake 3)
          r <- act clock s.tr s.signer s.view Leave
          yes <- admission s
          pure [ Tuple "admitted" (r === Right yes) ]
      , effectful "taken, the first answer lost and the resend answered by a gateway" do
          s <- setUp
          sent <- liftEffect (Ref.new 0)
          let
            gateway = s.tr
              { postAction = \body -> do
                  n <- liftEffect (Ref.modify (_ + 1) sent)
                  if n == 1 then do
                    _ <- s.tr.postAction body
                    throwError (error "answer lost")
                  else pure { status: 503, body: "Service Unavailable" }
              }
          r <- act clock gateway s.signer s.view Leave
          yes <- admission s
          pure [ Tuple "admitted" (r === Right yes) ]
      , effectful "not taken: the refusal stands, with its reason" do
          s <- setUp
          r <- act clock (never { status: 403, body: refusalBody "notAMember" } s.tr) s.signer s.view Leave
          pure [ Tuple "refused" (r === Right (Refused { status: 403, error: "notAMember", said: Nothing })) ]
      , effectful "not taken: a gateway's error stands" do
          s <- setUp
          r <- act clock (never { status: 502, body: "" } s.tr) s.signer s.view Leave
          pure [ Tuple "refused" (r === Right (Refused { status: 502, error: "", said: Nothing })) ]
      , effectful "not taken: no answer at all" do
          s <- setUp
          let down = s.tr { postAction = \_ -> throwError (error "no network") }
          r <- act clock down s.signer s.view Leave
          pure [ Tuple "unanswered" (r === Right Unanswered) ]
      , effectful "the history cannot be read: the outcome is unknown, and can be asked again" do
          results <- for
            [ instead { status: 502, body: "" }
            , never { status: 403, body: refusalBody "notAMember" }
            ]
            \answered -> do
              s <- setUp
              r <- act clock (answered (blind s.tr)) s.signer s.view Leave
              case r of
                Right (Unknown u) -> do
                  calls <- liftEffect (fakeCalls s.fake)
                  later <- taken s.tr s.signer.prefix u.digest
                  pure $ Tuple "unknown, then told"
                    ( Tuple u.why later ===
                        Tuple (Transport { status: 502, detail: "" })
                          (Right (not (Array.null calls.posts)))
                    )
                _ -> pure (Tuple "unknown" (Failed (show r)))
          pure results
      ]
  ]
