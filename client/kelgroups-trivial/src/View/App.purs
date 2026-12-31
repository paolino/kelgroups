-- | A read-only group viewer: a member gives their identifier and current
-- | key, and a group id is synced against the server the page came from
-- | (`KelGroups.Client.Sync`); the view shows the head, the roster and
-- | the chain, or the refusal (a gap names the missing digest). The key
-- | only signs the server's challenge to read, and stays in the page's
-- | memory; no action is signed here.
module View.App (appComponent) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Maybe (Maybe(..))
import Data.String as String
import Effect.Aff.Class (class MonadAff, liftAff)
import Effect.Class (liftEffect)
import Halogen as H
import Halogen.HTML as HH
import Halogen.HTML.Events as HE
import Halogen.HTML.Properties as HP
import KelGroups.Client.Address (addressText)
import KelGroups.Client.Api (httpTransport)
import KelGroups.Client.Group (GroupView, viewRecord, Mutation(..), Payload(..), Roster(..))
import KelGroups.Client.Jwk (parseJwkJson)
import KelGroups.Client.Kel (SyncRefusal(..), newerKindReason)
import KelGroups.Client.Reader (Reader, newReader)
import KelGroups.Client.ServerKey (serverKeyText)
import KelGroups.Client.Sync (sync)

data Status
  = Idle
  | Syncing
  | Synced GroupView
  | Refused SyncRefusal
  | BadKey String

type State =
  { group :: String
  , identifier :: String
  , key :: String
  , reader :: Maybe Reader
  , status :: Status
  }

data Action
  = SetGroup String
  | SetIdentifier String
  | SetKey String
  | Sync

appComponent :: forall q i o m. MonadAff m => H.Component q i o m
appComponent = H.mkComponent
  { initialState: const { group: "", identifier: "", key: "", reader: Nothing, status: Idle }
  , render
  , eval: H.mkEval H.defaultEval { handleAction = handleAction }
  }

handleAction :: forall o m. MonadAff m => Action -> H.HalogenM State Action () o m Unit
handleAction = case _ of
  SetGroup g -> H.modify_ _ { group = String.trim g }
  -- another identity or key is another reader, who has seen nothing
  SetIdentifier i -> H.modify_ _ { identifier = String.trim i, reader = Nothing, status = Idle }
  SetKey k -> H.modify_ _ { key = String.trim k, reader = Nothing, status = Idle }
  Sync -> do
    st <- H.get
    previous <- pure case st.status of
      Synced v | sameGroup st.group v -> Just v
      _ -> Nothing
    signedIn <- case st.reader of
      Just r -> pure (Right r)
      Nothing -> case parseJwkJson st.key of
        Left e -> pure (Left e)
        Right kp -> Right <$> liftEffect
          (newReader "" { prefix: st.identifier, secretKey: kp.secretKey })
    case signedIn of
      Left e -> H.modify_ _ { status = BadKey e }
      Right r -> do
        H.modify_ _ { reader = Just r, status = Syncing }
        synced <- liftAff (sync (httpTransport r) st.group previous)
        H.modify_ _ { status = either' Refused Synced synced }
  where
  sameGroup g v = (viewRecord v).group == g
  either' f s = case _ of
    Left e -> f e
    Right v -> s v

render :: forall m. State -> H.ComponentHTML Action () m
render st = HH.div [ HP.class_ (HH.ClassName "app") ]
  [ HH.div [ HP.class_ (HH.ClassName "header") ] [ HH.h1_ [ HH.text "kelgroups" ] ]
  , HH.div [ HP.class_ (HH.ClassName "form") ]
      [ HH.input
          [ HP.placeholder "your identifier"
          , HP.value st.identifier
          , HE.onValueInput SetIdentifier
          ]
      , HH.input
          [ HP.type_ HP.InputPassword
          , HP.placeholder "your current key (JWK)"
          , HP.value st.key
          , HE.onValueInput SetKey
          ]
      , HH.input
          [ HP.placeholder "group id: its founder's identifier"
          , HP.value st.group
          , HE.onValueInput SetGroup
          ]
      , HH.button
          [ HE.onClick (const Sync)
          , HP.disabled (st.group == "" || st.identifier == "" || st.key == "")
          ]
          [ HH.text "Sync" ]
      ]
  , case st.status of
      Idle -> HH.text ""
      Syncing -> HH.p_ [ HH.text "Syncing…" ]
      Refused r -> problem (refusal r)
      BadKey e -> problem ("Key not readable: " <> e)
      Synced v -> view v
  ]
  where
  problem message = HH.div [ HP.class_ (HH.ClassName "error-bar") ] [ HH.text message ]

view :: forall w i. GroupView -> HH.HTML w i
view gv =
  let
    v = viewRecord gv
    Roster r = v.roster
    role m = if Array.elem m r.admins then " (admin)" else ""
  in
    HH.div [ HP.class_ (HH.ClassName "members") ]
      [ HH.p_ [ HH.text ("Head: " <> v.head) ]
      , case v.waits of
          Nothing -> HH.text ""
          Just at -> HH.p_
            [ HH.text
                ( "This server does not serve the group yet. It waits at " <> addressText at
                    <> " for more than half of all the admins to say that the group comes here."
                )
            ]
      , HH.h2_ [ HH.text "Members" ]
      , HH.ul_ (map (\m -> HH.li_ [ HH.text (m <> role m) ]) r.members)
      , HH.h2_ [ HH.text ("Chain (" <> show (Array.length v.chain) <> " actions)") ]
      , HH.ol_ (map (\a -> HH.li_ [ HH.text (a.signer <> ": " <> payload a.payload) ]) v.chain)
      ]

payload :: Payload -> String
payload = case _ of
  Genesis _ k -> "genesis, on the server with the key " <> serverKeyText k
  Add x -> "add " <> x
  Propose m -> "propose " <> mutation m
  Approve i -> "approve " <> i
  Withdraw i -> "take back " <> i
  Leave -> "leave"
  Present -> "present"
  App _ -> "app"
  Come a k -> "the group comes to " <> addressText a <> ", with the key " <> serverKeyText k
  Vouch d _ -> "signs for the checkpoint of " <> d

mutation :: Mutation -> String
mutation = case _ of
  Remove x -> "remove " <> x
  Grant x -> "grant " <> x
  Revoke x -> "revoke " <> x
  Elect x -> "elect " <> x
  Configure _ -> "new settings"
  MoveTo a k -> "move to " <> addressText a <> ", with the key " <> serverKeyText k
  Accept k -> "accept the server's key " <> serverKeyText k

refusal :: SyncRefusal -> String
refusal = case _ of
  KelInvalid k -> "Invalid KEL " <> k.prefix <> " at s " <> show k.s <> ": " <> k.reason
  Gap g -> "Gap: missing " <> g.missing
  NotOnLine n -> "Not on the line: " <> n.digest
  RuleViolation r -> "Rule violation at " <> r.digest <> ": " <> r.class
  HistoryRewritten h -> "History rewritten: " <> h.prefix <> " at s " <> show h.s
  NotSigner n -> "Not a signer: " <> n.prefix
  Transport t -> "Server answered " <> show t.status <> ": " <> t.detail
  NewerKind k -> "History " <> k.prefix <> " at s " <> show k.s <> " " <> newerKindReason
