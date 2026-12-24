-- | Leaving a group against the stand-in server: INV-44-LEAVE/unit. A
-- | member who left reads the group no more, so the leave is confirmed
-- | from their own history, also when the answer was lost.
module Test.LeaveSpec (checks) where

import Prelude

import Data.Either (Either(..))
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Data.Traversable (for)
import Effect (Effect)
import Effect.Aff (Aff, throwError)
import Effect.Class (liftEffect)
import Effect.Exception (error)
import Effect.Ref as Ref
import JS.BigInt (BigInt)
import KelGroups.Client.Kel (SyncRefusal(..))
import KelGroups.Client.Group (GroupView, Payload(..), Signer)
import KelGroups.Client.Sync (Departure(..), Submission(..), Transport, act, leave, leftGroup, sync)
import Test.Check (check, effectful)
import Test.FakeServer (Fake, fakeTransport, loseAnswers, newFake)
import Test.Fixtures (testTime)
import Test.QuickCheck (Result(..), (===))
import Test.QuickCheck.Gen (randomSampleOne)
import Test.Transports (indexCalls, newCalls, recording)
import Test.World as W

clock :: Effect BigInt
clock = pure testTime

-- | A team on the stand-in, and member b's view and key.
setUp
  :: Aff
       { fake :: Fake
       , tr :: Transport
       , view :: GroupView
       , signer :: Signer
       , team :: W.Team
       }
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
  pure { fake, tr, view, signer, team: t }

departed :: Either SyncRefusal Departure -> Boolean
departed = case _ of
  Right (Departed _) -> true
  _ -> false

checks :: Array (Aff Boolean)
checks =
  [ check "INV-44-LEAVE/unit"
      "a leave is confirmed from the leaver's own history, never from the group"
      [ effectful "admitted" do
          s <- setUp
          calls <- newCalls
          r <- leave clock (recording calls s.tr) s.signer s.view
          groupReads <- indexCalls calls
          pure
            [ Tuple "gone" (departed r === true)
            , Tuple "the group is not read again" (groupReads === 0)
            ]
      , effectful "every answer lost after the server admitted it" do
          s <- setUp
          liftEffect (loseAnswers s.fake 3)
          r <- leave clock s.tr s.signer s.view
          pure [ Tuple "gone" (departed r === true) ]
      , effectful "nothing reached the server" do
          s <- setUp
          let down = s.tr { postAction = \_ -> throwError (error "no network") }
          r <- leave clock down s.signer s.view
          pure [ Tuple "not left" (r === Right (NotLeft Unanswered)) ]
      , effectful "refused" do
          s <- setUp
          let no = s.tr { postAction = \_ -> pure { status: 403, body: "{\"error\":\"notAMember\",\"detail\":\"not a member\"}" } }
          r <- leave clock no s.signer s.view
          pure [ Tuple "not left" (r === Right (NotLeft (Refused { status: 403, error: "notAMember" }))) ]
      , effectful "the confirmation cannot be read, then it can" do
          s <- setUp
          down <- liftEffect (Ref.new true)
          let
            flaky = s.tr
              { getOwnKel = \p -> do
                  off <- liftEffect (Ref.read down)
                  if off then pure { status: 500, body: "" } else s.tr.getOwnKel p
              }
          r <- leave clock flaky s.signer s.view
          case r of
            Right (Unconfirmed u) -> do
              liftEffect (Ref.write false down)
              confirmed <- leftGroup flaky s.signer.prefix u.digest
              other <- leftGroup flaky s.signer.prefix "Enone"
              pure
                [ Tuple "why" (u.why === Transport { status: 500, detail: "" })
                , Tuple "then confirmed" (confirmed === Right true)
                , Tuple "only that action" (other === Right false)
                ]
            _ -> pure [ Tuple "unconfirmed" (Failed (show r)) ]
      , effectful "a gateway answers for the server, which never got it" do
          s <- setUp
          let gateway = s.tr { postAction = \_ -> pure { status: 502, body: "" } }
          r <- leave clock gateway s.signer s.view
          pure [ Tuple "not left, and not refused" (r === Right (NotLeft Unanswered)) ]
      , effectful "an answer that settles nothing, after the server admitted it" do
          results <- for unsettled \answer -> do
            s <- setUp
            let gateway = s.tr { postAction = \body -> s.tr.postAction body $> answer }
            r <- leave clock gateway s.signer s.view
            pure (Tuple ("gone after " <> show answer) (departed r === true))
          pure results
      , effectful "the first answer lost, the resend answered by a gateway" do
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
          r <- leave clock gateway s.signer s.view
          pure [ Tuple "gone" (departed r === true) ]
      , effectful "an answer that settles nothing, and the history cannot be read" do
          s <- setUp
          let
            gateway = s.tr
              { postAction = \body -> s.tr.postAction body $> { status: 502, body: "" }
              , getOwnKel = \_ -> pure { status: 502, body: "" }
              }
          r <- leave clock gateway s.signer s.view
          case r of
            Right (Unconfirmed u) -> do
              confirmed <- leftGroup s.tr s.signer.prefix u.digest
              pure [ Tuple "confirmed later" (confirmed === Right true) ]
            _ -> pure [ Tuple "unconfirmed" (Failed (show r)) ]
      , effectful "an admin's action answered by a gateway is not called refused" do
          s <- setUp
          let gateway = s.tr { postAction = \body -> s.tr.postAction body $> { status: 504, body: "" } }
          r <- act clock gateway s.signer s.view Present
          pure [ Tuple "unanswered" (r === Right Unanswered) ]
      ]
  ]
  where
  -- answers that do not say whether the action was taken
  unsettled =
    [ { status: 502, body: "" }
    , { status: 504, body: "<html>Gateway Timeout</html>" }
    , { status: 200, body: "" }
    , { status: 500, body: "{\"error\":\"internal\",\"detail\":\"\"}" }
    , { status: 403, body: "Forbidden" }
    , { status: 404, body: "{\"error\":\"badRequest\",\"message\":\"not found\"}" }
    ]
