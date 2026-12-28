-- | The client against the real `kelgroups-server` over HTTP:
-- | INV-41-SAME/e2e, INV-41-GAP/e2e, INV-41-RETRY/e2e, INV-41-RACE/e2e and
-- | INV-41-OWN/e2e. Identities and groups are built through the server's
-- | own `POST /kel` and `POST /actions` with legitimately signed events
-- | (`Test.World`); adversarial cases wrap the real transport and alter or
-- | drop real answers (`Test.Transports`). Expected heads come from the
-- | server's admission answers.
module Test.E2ESpec (checks) where

import Prelude

import Data.Argonaut.Core (fromString)
import KelGroups.Client.Exact (parseExact)
import Data.Array as Array
import Data.Set as Set
import JS.BigInt as BigInt
import Data.Either (Either(..), isRight)
import Data.Foldable (for_)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, isJust)
import Data.String (Pattern(..), contains, stripPrefix)
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..), fst)
import Effect.Aff (Aff, Milliseconds(..), delay, throwError)
import Effect.Class (liftEffect)
import Effect.Exception (error)
import Effect.Ref as Ref
import FFI.Fetch as Fetch
import KelGroups.Client.Address (address, addressText)
import KelGroups.Client.Api (askServerKey, httpTransport, systemClock)
import KelGroups.Client.Copy (downloadCopy, readCopy, startCopy)
import KelGroups.Client.Reader (fetchHttp, newReader, newReaderOver)
import KelGroups.Client.Group (GroupView, Mutation(..), Payload(..), Roster(..), Signer, Word(..), replayGroup, signAction, viewRecord)
import KelGroups.Client.Kel (SyncRefusal(..), decodeSignedEvent, encodeSignedEvent, kelSn, kelTip, validateKel)
import KelGroups.Client.Said (Answer(..), holds)
import KelGroups.Client.ServerKey (serverKey, serverKeyText)
import KelGroups.Client.Sync (Submission(..), Transport, act, submit, sync, syncHeard)
import Keri.Event (Event(..), eventDigest)
import Keri.Kel (SignedEvent)
import Test.Check (check, effectful)
import Test.ExactSpec (appData, beyond, genesisText, serverOrder)
import Test.Fixtures (addP, approveP, configJ, digestOf, genKeys, genesisWith, grantM, incept, inceptAs, interact, interactText, joining, proposeP, removeM)
import Test.PurposeSpec as Purpose
import Keri.Crypto.Digest (computeSaid)
import Test.GroupSpec (matches)
import Test.MoveSpec (copyOf, movedBy)
import Test.QuickCheck (Result(..), (===))
import Test.QuickCheck.Gen (randomSampleOne)
import Test.Transports (dropEvent, kelCalls, losing, newCalls, omitPrefix, posts, recording, reverseIndex)
import Test.World (Intent(..), Team, World, foundAt, genTeamAt, ident, kels, rotateIn, signerOf)
import Test.World as W

-- --------------------------------------------------------
-- Building on the server
-- --------------------------------------------------------

postTo :: String -> String -> SignedEvent -> Aff { status :: Int, body :: String }
postTo base path se =
  Fetch.fetch (base <> path) { method: "POST", body: encodeSignedEvent se }

admitted :: String -> { status :: Int, body :: String } -> Aff Unit
admitted what r =
  unless (r.status == 200) $
    throwError (error (what <> " refused by the server: " <> show r.status <> " " <> r.body))

-- | A team (a admin, b member, c and u outside) hosted and set up on the
-- | server: every inception through `POST /kel`, every action through
-- | `POST /actions`.
serverTeam :: String -> Aff Team
serverTeam base = do
  now <- liftEffect systemClock
  key <- keyOf base
  t <- liftEffect (randomSampleOne (genTeamAt key now))
  for_ [ t.a, t.b, t.c, t.u ] \p -> case ident p t.world >>= \id -> Array.head id.events of
    Just icp -> postTo base "/kel" icp >>= admitted "inception"
    Nothing -> throwError (error "no inception")
  for_ t.world.log \l -> postTo base "/actions" l.event >>= admitted "setup action"
  pure t

-- | The key the server signs with, as it tells it.
keyOf :: String -> Aff String
keyOf base = askServerKey fetchHttp base >>= either' (fail "the server's key") (pure <<< serverKeyText)

-- | A change signed by the scenario, every action of it admitted by the
-- | server.
serverAct :: String -> String -> Intent -> World -> Aff World
serverAct base s i w = serverSigned base w (W.act s i w)

-- | What the scenario signed since, every action of it admitted by the
-- | server.
serverSigned :: String -> World -> World -> Aff World
serverSigned base w w' = do
  for_ (Array.drop (Array.length w.log) w'.log) \l ->
    postTo base "/actions" l.event >>= admitted "action"
  pure w'

-- | A rotation hosted by the server.
serverRotate :: String -> String -> World -> Aff World
serverRotate base s w = do
  w' <- liftEffect (randomSampleOne (rotateIn s w))
  case ident s w' >>= \id -> Array.last id.events of
    Just rot -> postTo base "/kel" rot >>= admitted "rotation"
    Nothing -> throwError (error "no rotation")
  pure w'

-- --------------------------------------------------------
-- Views
-- --------------------------------------------------------

tipOf :: String -> GroupView -> String
tipOf p gv = case Map.lookup p (viewRecord gv).kels of
  Just k -> kelTip k
  Nothing -> ""

snIn :: String -> GroupView -> Int
snIn p gv = case Map.lookup p (viewRecord gv).kels of
  Just k -> kelSn k
  Nothing -> -1

chainDigests :: GroupView -> Array String
chainDigests gv = map _.digest (viewRecord gv).chain

headOf :: GroupView -> String
headOf gv = (viewRecord gv).head

occurrences :: String -> GroupView -> Int
occurrences d v = Array.length (Array.filter (_ == d) (chainDigests v))

priorOf :: SignedEvent -> String
priorOf se = case se.event of
  Interaction d -> d.priorDigest
  _ -> ""

postedDigest :: String -> String
postedDigest body = case parseExact body >>= decodeSignedEvent of
  Right se -> eventDigest se.event
  Left _ -> ""

fail :: forall a. String -> Aff a
fail = throwError <<< error

viewOf :: Either SyncRefusal GroupView -> Aff GroupView
viewOf = case _ of
  Right v -> pure v
  Left r -> fail ("sync refused: " <> show r)

copied :: Either SyncRefusal String -> Aff String
copied = case _ of
  Right text -> pure text
  Left r -> fail ("no copy: " <> show r)

signer :: String -> World -> Aff Signer
signer p w = case signerOf p w of
  Just s -> pure s
  Nothing -> fail "no signer key"

-- --------------------------------------------------------
-- Reading
-- --------------------------------------------------------

-- | The transport of the member who signs as this identity.
asReader :: String -> String -> World -> Aff Transport
asReader base p w = do
  s <- signer p w
  httpTransport <$> liftEffect (newReader base s)

-- | The status a sync was refused with, 200 when it was not.
statusOf :: Either SyncRefusal GroupView -> Int
statusOf = case _ of
  Right _ -> 200
  Left (Transport r) -> r.status
  Left _ -> 0

-- --------------------------------------------------------
-- Checks
-- --------------------------------------------------------

checks :: String -> Array (Aff Boolean)
checks base =
  [ check "INV-41-SAME/e2e"
      "two clients syncing one group, KELs fetched in different orders, see the equal view"
      [ effectful "a group with membership changes and rotations" do
          t <- serverTeam base
          w <-
            serverAct base t.b (IApp (fromString "b1")) t.world
              >>= serverRotate base t.c
              >>= serverAct base t.a (IAdd t.c)
              >>= serverAct base t.c (IApp (fromString "c1"))
              >>= serverRotate base t.a
              >>= serverAct base t.a (IGrant t.b)
              >>= serverAct base t.b (IRemove t.c)
          http <- asReader base t.a w
          callsOne <- newCalls
          callsTwo <- newCalls
          one <- sync (recording callsOne http) w.group Nothing
          two <- sync (recording callsTwo (reverseIndex http)) w.group Nothing
          stale <- sync http w.group Nothing
          orderOne <- map fst <$> kelCalls callsOne
          orderTwo <- map fst <$> kelCalls callsTwo
          pure
            [ Tuple "the two clients fetched the KELs in different orders"
                ( Tuple (Array.length orderOne >= 3) (Tuple (orderTwo == Array.reverse orderOne) (orderTwo /= orderOne))
                    === Tuple true (Tuple true true)
                )
            , Tuple "equal views" (bothViews one two)
            , Tuple "the scenario's view" (matches w one)
            , Tuple "a second instance" (bothViews stale one)
            ]
      , effectful "a view refreshed from an earlier sync equals a fresh one" do
          t <- serverTeam base
          http <- asReader base t.a t.world
          early <- sync http t.world.group Nothing >>= viewOf
          w <-
            serverAct base t.b (IApp (fromString "b1")) t.world
              >>= serverRotate base t.b
              >>= serverAct base t.a (IAdd t.c)
          refreshed <- sync http w.group (Just early)
          fresh <- sync (reverseIndex http) w.group Nothing
          pure [ Tuple "refreshed = fresh" (bothViews refreshed fresh), Tuple "the scenario's view" (matches w fresh) ]
      , effectful "a real KEL answered for another index entry is refused, in either index order" do
          t <- serverTeam base
          w <- serverAct base t.b (IApp (fromString "b1")) t.world
          http <- asReader base t.a w
          let
            substituted = http { getKel = \g p after -> if p == t.b then http.getKel g t.a after else http.getKel g p after }
            mismatch = Left (KelInvalid { prefix: t.b, s: 0, reason: "prefixMismatch" })
          one <- sync substituted w.group Nothing
          two <- sync (reverseIndex substituted) w.group Nothing
          pure
            [ Tuple "index order" (map (const unit) one === mismatch)
            , Tuple "reversed index order" (map (const unit) two === mismatch)
            ]
      ]
  , check "INV-41-GAP/e2e"
      "an event removed from a real KEL answer or a KEL omitted from the real index is a Gap; nothing is sent"
      [ effectful "(a) interior action removed from its member KEL" do
          t <- serverTeam base
          http <- asReader base t.a t.world
          before <- sync http t.world.group Nothing >>= viewOf
          w1 <- serverAct base t.b (IApp (fromString "x")) t.world
          let x = w1.head
          w <- serverAct base t.a (IApp (fromString "y")) w1
          fresh <- newCalls
          r1 <- sync (recording fresh (dropEvent x http)) w.group Nothing
          p1 <- posts fresh
          stale <- newCalls
          sa <- signer t.a w
          r2 <- act systemClock (recording stale (dropEvent x http)) sa before (App (fromString "z"))
          p2 <- posts stale
          pure
            [ Tuple "fresh sync: Gap" (map (const unit) r1 === Left (Gap { missing: x }))
            , Tuple "fresh sync: nothing sent" (Array.length p1 === 0)
            , Tuple "re-sign after a 409: Gap" (map (const unit) r2 === Left (Gap { missing: x }))
            , Tuple "re-sign after a 409: only the first post sent" (Array.length p2 === 1)
            ]
      , effectful "(b) KEL of the signer of an interior action omitted from the index" do
          t <- serverTeam base
          http <- asReader base t.a t.world
          before <- sync http t.world.group Nothing >>= viewOf
          w1 <- serverAct base t.b (IApp (fromString "x")) t.world
          let x = w1.head
          w <- serverAct base t.a (IApp (fromString "y")) w1
          fresh <- newCalls
          r1 <- sync (recording fresh (omitPrefix t.b http)) w.group Nothing
          p1 <- posts fresh
          stale <- newCalls
          sa <- signer t.a w
          r2 <- act systemClock (recording stale (omitPrefix t.b http)) sa before (App (fromString "z"))
          p2 <- posts stale
          pure
            [ Tuple "fresh sync: Gap" (map (const unit) r1 === Left (Gap { missing: x }))
            , Tuple "fresh sync: nothing sent" (Array.length p1 === 0)
            , Tuple "re-sign after a 409: Gap" (map (const unit) r2 === Left (Gap { missing: x }))
            , Tuple "re-sign after a 409: only the first post sent" (Array.length p2 === 1)
            ]
      ]
  , check "INV-41-RETRY/e2e"
      "a lost answer is resent with identical bytes, admitted once, and both clients agree"
      [ effectful "first answer lost after the server admitted" do
          t <- serverTeam base
          http <- asReader base t.a t.world
          view <- sync http t.world.group Nothing >>= viewOf
          sa <- signer t.a t.world
          lose <- liftEffect (Ref.new 1)
          calls <- newCalls
          r <- act systemClock (recording calls (losing lose http)) sa view (App (fromString "retry"))
          sent <- posts calls
          let d = maybe' "" (map postedDigest (Array.head sent))
          one <- sync http t.world.group Nothing >>= viewOf
          two <- sync (reverseIndex http) t.world.group Nothing >>= viewOf
          pure
            [ Tuple "two identical posts" (Tuple (Array.length sent) (Array.length (Array.nub sent)) === Tuple 2 1)
            , Tuple "the resend answered as the admission"
                (map admittedHead r === Right d)
            , Tuple "on the chain exactly once" (occurrences d one === 1)
            , Tuple "it is the head" (headOf one === d)
            , Tuple "both clients agree" (one === two)
            ]
      ]
  , check "INV-41-RACE/e2e"
      "the loser of a race fetches only new suffixes of moved KELs, re-signs and is admitted"
      [ effectful "two members sign against one head" do
          t <- serverTeam base
          http <- asReader base t.a t.world
          va <- sync http t.world.group Nothing >>= viewOf
          vb <- sync http t.world.group Nothing >>= viewOf
          sa <- signer t.a t.world
          sb <- signer t.b t.world
          own <- asReader base t.b t.world
          ra <- act systemClock http sa va (App (fromString "a wins"))
          calls <- newCalls
          rb <- act systemClock (recording calls own) sb vb (App (fromString "b re-signs"))
          sent <- posts calls
          fetched <- kelCalls calls
          one <- sync http t.world.group Nothing >>= viewOf
          two <- sync (reverseIndex http) t.world.group Nothing >>= viewOf
          let
            da = either' "" admittedHead ra
            db = either' "" admittedHead rb
          pure
            [ Tuple "the winner admitted" (map isAdmitted ra === Right true)
            , Tuple "the loser admitted after re-signing"
                (Tuple (map isAdmitted rb) (Array.length (Array.nub sent)) === Tuple (Right true) 2)
            , Tuple "only the moved KEL fetched, only its suffix"
                (fetched === [ Tuple t.a (Just (snIn t.a vb)) ])
            , Tuple "both on the chain, the loser last"
                (Array.takeEnd 2 (chainDigests one) === [ da, db ])
            , Tuple "final views equal" (one === two)
            ]
      ]
  , check "exact-bytes/e2e"
      "integers past 2^53 and application keys like numbers are read and signed as the server writes them"
      [ effectful "a group with such settings, and such application data" do
          now <- liftEffect systemClock
          a <- liftEffect (randomSampleOne (incept <$> genKeys <*> genKeys))
          sa <- case Array.head a.current.pairs of
            Just kp -> pure { prefix: a.prefix, secretKey: kp.secretKey }
            Nothing -> fail "no key"
          http <- httpTransport <$> liftEffect (newReader base sa)
          key <- keyOf base
          case Array.head a.events of
            Just icp -> postTo base "/kel" icp >>= admitted "inception"
            Nothing -> fail "no inception"
          let
            Tuple genesis _ = interactText [ genesisText key now beyond ] a
            g = a.prefix
          postTo base "/actions" genesis >>= admitted "genesis"
          v0 <- sync http g Nothing >>= viewOf
          calls <- newCalls
          r <- act systemClock (recording calls http) sa v0 (App appData)
          sent <- posts calls
          v1 <- sync http g (Just v0) >>= viewOf
          pure
            [ Tuple "the server admits the client's bytes" (map isAdmitted r === Right true)
            , Tuple "sent in the server's key order"
                (map (contains (Pattern serverOrder)) sent === [ true ])
            , Tuple "and the client replays them" (Array.length (chainDigests v1) === 2)
            ]
      ]
  , check "INV-41-OWN/e2e"
      "an own action is history only once a sync sees it; until then the next p is the validated tip"
      [ effectful "after a 200 and after lost answers" do
          t <- serverTeam base
          http <- asReader base t.a t.world
          now <- liftEffect systemClock
          v0 <- sync http t.world.group Nothing >>= viewOf
          sa <- signer t.a t.world
          r1 <- act systemClock http sa v0 (App (fromString "one"))
          let
            d1 = either' "" admittedHead r1
            next0 = signAction sa now v0 (App (fromString "next"))
          v1 <- sync http t.world.group (Just v0) >>= viewOf
          lose <- liftEffect (Ref.new 3)
          calls <- newCalls
          r2 <- act systemClock (recording calls (losing lose http)) sa v1 (App (fromString "lost"))
          sent <- posts calls
          let
            d2 = maybe' "" (map postedDigest (Array.head sent))
            next1 = signAction sa now v1 (App (fromString "next"))
          v2 <- sync http t.world.group (Just v1) >>= viewOf
          pure
            [ Tuple "after a 200 the next p is the validated tip, not the answered action"
                (Tuple (map priorOf next0) (occurrences d1 v0) === Tuple (Right (tipOf t.a v0)) 0)
            , Tuple "a sync that sees it makes it history"
                (Tuple (tipOf t.a v1) (occurrences d1 v1) === Tuple d1 1)
            , Tuple "after lost answers: admitted as its history says, the next p is the validated tip"
                (Tuple (map admittedHead r2) (map priorOf next1) === Tuple (Right d2) (Right d1))
            , Tuple "a sync that sees the lost one makes it history"
                (Tuple (tipOf t.a v2) (occurrences d2 v2) === Tuple d2 1)
            ]
      ]
  , check "INV-61-INCEPTION/e2e"
      "the server and the client accept the same inceptions"
      [ effectful "each of the written cases, the same bytes to both" do
          let
            one c = do
              cur <- liftEffect (randomSampleOne genKeys)
              nxt <- liftEffect (randomSampleOne genKeys)
              let id = inceptAs c.anchors cur nxt
              case Array.head id.events of
                Nothing -> pure (Tuple c.name (Failed "no inception"))
                Just se -> do
                  r <- postTo base "/kel" se
                  let
                    server
                      | r.status == 200 = true
                      | otherwise = false
                    client = isRight (validateKel id.events)
                    wanted = isJust c.says
                  pure $ Tuple c.name
                    ( Tuple (Tuple server client) (server || says "noGroupNamed" r)
                        === Tuple (Tuple wanted wanted) true
                    )
          traverse one Purpose.cases
      ]
  , check "INV-61-ONE-GROUP/e2e"
      "the server and the client refuse the same actions on the same bytes"
      [ effectful "an add of an identity made elsewhere, or to found" do
          t <- serverTeam base
          other <- liftEffect
            (randomSampleOne (joining (computeSaid "another group") <$> genKeys <*> genKeys))
          founding <- liftEffect (randomSampleOne (incept <$> genKeys <*> genKeys))
          let
            one name id = do
              case Array.head id.events of
                Just icp -> postTo base "/kel" icp >>= admitted "inception"
                Nothing -> throwError (error "no inception")
              let
                w = W.act t.a (IAdd id.prefix)
                  t.world { ids = Map.insert id.prefix id t.world.ids }
              r <- case Array.last w.log of
                Just l -> postTo base "/actions" l.event
                Nothing -> throwError (error "no action")
              pure
                [ Tuple (name <> ", the server")
                    (says "madeForAnotherGroup" r === true)
                , Tuple (name <> ", the client")
                    (replayed w === Left (RuleViolation { digest: w.head, class: "madeForAnotherGroup" }))
                ]
          first <- one "made for another group" other
          second <- one "a founder's" founding
          pure (first <> second)
      , effectful "a founding by an identity made for a group" do
          now <- liftEffect systemClock
          a <- liftEffect
            (randomSampleOne (joining (computeSaid "another group") <$> genKeys <*> genKeys))
          case Array.head a.events of
            Just icp -> postTo base "/kel" icp >>= admitted "inception"
            Nothing -> throwError (error "no inception")
          key <- keyOf base
          let w = foundAt key now a []
          r <- case Array.head w.log of
            Just l -> postTo base "/actions" l.event
            Nothing -> throwError (error "no genesis")
          pure
            [ Tuple "the server" (says "notAFounder" r === true)
            , Tuple "the client"
                (replayed w === Left (RuleViolation { digest: w.head, class: "notAFounder" }))
            ]
      ]
  , check "INV-44-READ/e2e"
      "only current members read a group, from the add to the removal or the leave, with their present key"
      [ effectful "a stranger, of a group and of none" do
          t <- serverTeam base
          stranger <- asReader base t.u t.world
          there <- sync stranger t.world.group Nothing
          absent <- sync stranger "EAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" Nothing
          pure
            [ Tuple "refused" (statusOf there === 403)
            , Tuple "the same answer" (map (const unit) absent === map (const unit) there)
            ]
      , effectful "added and removed" do
          t <- serverTeam base
          tb <- asReader base t.b t.world
          tc <- asReader base t.c t.world
          member <- sync tb t.world.group Nothing
          outside <- sync tc t.world.group Nothing
          w <-
            serverAct base t.b (IApp (fromString "b1")) t.world
              >>= serverAct base t.a (IAdd t.c)
              >>= serverAct base t.a (IRemove t.b)
          removed <- sync tb w.group Nothing
          added <- sync tc w.group Nothing
          pure
            [ Tuple "read as a member" (statusOf member === 200)
            , Tuple "not before the add" (statusOf outside === 403)
            , Tuple "not after the removal" (statusOf removed === 403)
            , Tuple "the added member rebuilds the group, the removed one's actions included" (matches w added)
            ]
      , effectful "a leave whose answers are all lost" do
          t <- serverTeam base
          tb <- asReader base t.b t.world
          view <- sync tb t.world.group Nothing >>= viewOf
          sb <- signer t.b t.world
          lose <- liftEffect (Ref.new 3)
          r <- act systemClock (losing lose tb) sb view Leave
          after <- sync tb t.world.group (Just view)
          pure
            [ Tuple "confirmed gone" (map isAdmitted r === Right true)
            , Tuple "and reads no more" (statusOf after === 403)
            ]
      , effectful "a leave taken, and refused on the way back" do
          t <- serverTeam base
          ta <- asReader base t.a t.world
          tb <- asReader base t.b t.world
          view <- sync tb t.world.group Nothing >>= viewOf
          sb <- signer t.b t.world
          let
            gateway = tb
              { postAction = \body -> tb.postAction body $>
                  { status: 403, body: "{\"error\":\"notAMember\",\"detail\":\"refused\"}" }
              }
          r <- act systemClock gateway sb view Leave
          others <- sync ta t.world.group Nothing >>= viewOf
          let
            left = case r of
              Right (Admitted a) -> occurrences a.head others
              _ -> 0
          pure
            [ Tuple "confirmed gone" (map isAdmitted r === Right true)
            , Tuple "the other member has the same leave, once" (left === 1)
            , Tuple "and the group without them" (isMember t.b others === false)
            ]
      , effectful "a replaced key" do
          t <- serverTeam base
          old <- asReader base t.b t.world
          before <- sync old t.world.group Nothing
          w <- serverRotate base t.b t.world
          stale <- sync old w.group Nothing
          new <- asReader base t.b w
          fresh <- sync new w.group Nothing
          pure
            [ Tuple "read before" (statusOf before === 200)
            , Tuple "the old key reads no more" (statusOf stale === 401)
            , Tuple "the new one does" (matches w fresh)
            ]
      , effectful "a proof signed for another host" do
          t <- serverTeam base
          s <- signer t.a t.world
          elsewhere <- httpTransport <$> liftEffect (newReaderOver fetchHttp { base, host: "127.0.0.1:1" } s)
          r <- sync elsewhere t.world.group Nothing
          pure [ Tuple "refused" (statusOf r === 401) ]
      ]
  , check "move/e2e"
      "the file the server gives is the group, and starts it again where the admins moved it"
      [ effectful "closed, downloaded, read, started by a member, and gone on with" do
          t <- serverTeam base
          let
            here = fromMaybe base (stripPrefix (Pattern "http://") base)
            again = W.act t.b (IApp (fromString "after"))
          before <- serverAct base t.b (IApp (fromString "before")) t.world
          key <- keyOf base
          moved <- serverSigned base before (movedBy key here t { world = before })
          reader <- signer t.b moved >>= liftEffect <<< newReader base
          closed <- case Array.last (again moved).log of
            Just l -> postTo base "/actions" l.event
            Nothing -> fail "no action"
          file <- downloadCopy reader t.world.group >>= copied
          started <- startCopy reader file
          served <- sync (httpTransport reader) t.world.group Nothing
          after <- serverSigned base moved (again moved)
          later <- downloadCopy reader t.world.group >>= copied
          pure
            [ Tuple "closed where it was" (says "movedAway" closed === true)
            , Tuple "the file is the group" (matches moved (readCopy file))
            , Tuple "started" (map _.waits started === Right Nothing)
            , Tuple "the same group" (matches moved served)
            , Tuple "and later files too" (matches after (readCopy later))
            ]
      ]
  , check "leave/e2e"
      "a server given a copy it never saw waits, and serves once the admins say the group comes"
      [ effectful "handed in by a member, signed for by its admin, served" do
          now <- liftEffect systemClock
          key <- keyOf base
          t <- liftEffect (randomSampleOne (genTeamAt key now))
          let
            here = fromMaybe base (stripPrefix (Pattern "http://") base)
            -- the histories of the group alone: c and u never were in it
            alone = t.world { ids = Map.delete t.c (Map.delete t.u t.world.ids) }
          reader <- signer t.a t.world >>= liftEffect <<< newReader base
          started <- startCopy reader (copyOf alone)
          held <- sync (httpTransport reader) t.world.group Nothing >>= viewOf
          sa <- signer t.a t.world
          said <- case address here, serverKey key of
            Right a, Right k -> act systemClock (httpTransport reader) sa held (Come a k)
            _, _ -> fail "no address or key of the server"
          served <- sync (httpTransport reader) t.world.group Nothing >>= viewOf
          let waitsOf v = addressText <$> (viewRecord v).waits
          pure
            [ Tuple "taken to wait" (map (map addressText <<< _.waits) started === Right (Just here))
            , Tuple "and the reader is told" (waitsOf held === Just here)
            , Tuple "the word is taken" (map isAdmitted said === Right true)
            , Tuple "served" (waitsOf served === Nothing)
            , Tuple "and here" (map addressText (viewRecord served).state.place === Just here)
            ]
      ]
  , check "take-back/e2e"
      "the proposer alone takes a proposal back, and the server and the client read it the same"
      [ effectful "proposed, refused to another, taken back, read" do
          t <- serverTeam base
          ha <- asReader base t.a t.world
          hb <- asReader base t.b t.world
          sa <- signer t.a t.world
          sb <- signer t.b t.world
          v0 <- sync ha t.world.group Nothing >>= viewOf
          asked <- act systemClock ha sa v0 (Propose (Grant t.b)) >>= case _ of
            Right (Admitted a) -> pure a.head
            _ -> fail "the proposal was not admitted"
          v1 <- sync ha t.world.group (Just v0) >>= viewOf
          vb <- sync hb t.world.group Nothing >>= viewOf
          now <- liftEffect systemClock
          other <- case signAction sb now vb (Withdraw asked) of
            Right se -> postTo base "/actions" se
            Left _ -> fail "not signed"
          taken <- act systemClock ha sa v1 (Withdraw asked)
          v2 <- sync ha t.world.group (Just v1) >>= viewOf
          anew <- sync hb t.world.group Nothing
          let openIn v = Array.length (viewRecord v).state.proposals
          pure
            [ Tuple "open" (openIn v1 === 1)
            , Tuple "refused to another" (says "notProposer" other === true)
            , Tuple "taken back" (map isAdmitted taken === Right true)
            , Tuple "gone" (openIn v2 === 0)
            , Tuple "the same read from the start" (bothViews (Right v2) anew)
            ]
      , effectful "of two questions, the other one stays as it was" do
          now <- liftEffect systemClock
          key <- keyOf base
          a <- liftEffect (randomSampleOne (incept <$> genKeys <*> genKeys))
          b <- liftEffect (randomSampleOne (joining a.prefix <$> genKeys <*> genKeys))
          c <- liftEffect (randomSampleOne (joining a.prefix <$> genKeys <*> genKeys))
          d <- liftEffect (randomSampleOne (joining a.prefix <$> genKeys <*> genKeys))
          for_ [ a, b, c, d ] \p -> case Array.head p.events of
            Just icp -> postTo base "/kel" icp >>= admitted "inception"
            Nothing -> throwError (error "no inception")
          let
            -- the oldest time the server takes, with room to send the setup
            then_ = now - BigInt.fromInt 285
            Tuple founding a' =
              interact [ genesisWith (configJ 301.0 301.0) key then_ ] a
            unsent =
              { ids: Map.fromFoldable (map (\p -> Tuple p.prefix p) [ a', b, c, d ])
              , group: a.prefix
              , time: then_
              , head: digestOf founding
              , log: []
              , members: Set.singleton a.prefix
              , admins: Set.singleton a.prefix
              }
            step s payload w = W.sign w.head s payload w
            added = Array.foldl (\w x -> step a.prefix (addP x) w) unsent
              [ b.prefix, c.prefix, d.prefix ]
            -- three admins, so that one approval is no majority of them all
            first = step a.prefix (proposeP (grantM b.prefix)) added
            one = step a.prefix (approveP first.head) first
            next = step a.prefix (proposeP (grantM d.prefix)) one
            granted = step b.prefix (approveP next.head) next
            asked = step b.prefix (proposeP (removeM c.prefix)) granted
            theirs = asked.head
          postTo base "/actions" founding >>= admitted "genesis"
          _ <- serverSigned base unsent asked
          -- the other admins fall silent 301 seconds after their last
          -- signature
          sent <- liftEffect systemClock
          let left = then_ + BigInt.fromInt 303 - sent
          delay (Milliseconds (1000.0 * max 0.0 (BigInt.toNumber left)))
          later <- liftEffect systemClock
          let
            waiting = step a.prefix (approveP theirs) (asked { time = later })
            second = step a.prefix (proposeP (grantM c.prefix)) waiting
            mine = second.head
          http <- asReader base a.prefix second
          sa <- signer a.prefix second
          _ <- serverSigned base asked second
          before <- sync http a.prefix Nothing >>= viewOf
          taken <- act systemClock http sa before (Withdraw mine)
          after <- sync http a.prefix (Just before) >>= viewOf
          let
            proposals v = (viewRecord v).state.proposals
            kept = Array.filter (\p -> p.id == theirs) (proposals before)
          pure
            [ Tuple "two are open" (map _.id (proposals before) === [ theirs, mine ])
            , Tuple "one approved, by the other admin"
                (map _.approvals kept === [ [ a.prefix ] ])
            , Tuple "and waiting" (map (isJust <<< _.due) kept === [ true ])
            , Tuple "taken back" (map isAdmitted taken === Right true)
            , Tuple "the other as it was" (proposals after === kept)
            ]
      ]
  , check "said/e2e"
      "what the server signs of a group holds with the key the group accepts, and a refusal is signed too"
      [ effectful "an action taken, an action refused, and the group read" do
          t <- serverTeam base
          http <- asReader base t.a t.world
          sa <- signer t.a t.world
          v0 <- sync http t.world.group Nothing >>= viewOf
          taken <- act systemClock http sa v0 (App (fromString "one"))
          heard <- syncHeard http t.world.group (Just v0)
          -- the same place of the line again, on a view that is behind
          now <- liftEffect systemClock
          late <- case signAction sa now v0 (App (fromString "two")) of
            Right se -> submit http se
            Left _ -> fail "not signed"
          let
            chain = either' [] (chainDigests <<< _.view) heard
            answerOf s = s >>= holds
          pure
            [ Tuple "taken" case taken of
                Right (Admitted a) -> case answerOf a.said of
                  Just (Last l) -> Tuple l.group l.last === Tuple t.world.group a.head
                  _ -> Failed "no signed answer"
                _ -> Failed "not admitted"
            , Tuple "read" case heard of
                Right { view, word: Agreed s } -> case holds s of
                  Just (Last l) -> l.last === headOf view
                  _ -> Failed "no signed answer"
                Right { word } -> Failed (show word)
                Left r -> Failed (show r)
            , Tuple "refused" case late of
                Refused r -> case answerOf r.said of
                  Just (Refusal a) -> a.head === Array.last chain
                  _ -> Failed "no signed answer"
                _ -> Failed "not refused"
            ]
      ]
  ]

-- | Two views, both produced, and equal.
bothViews :: Either SyncRefusal GroupView -> Either SyncRefusal GroupView -> Result
bothViews a b = case a, b of
  Right x, Right y -> x === y
  _, _ -> Failed ("no view: " <> show (map (const unit) a) <> " " <> show (map (const unit) b))

isMember :: String -> GroupView -> Boolean
isMember p gv = case (viewRecord gv).roster of
  Roster r -> Array.elem p r.members

admittedHead :: Submission -> String
admittedHead = case _ of
  Admitted a -> a.head
  _ -> ""

isAdmitted :: Submission -> Boolean
isAdmitted = case _ of
  Admitted _ -> true
  _ -> false

maybe' :: forall a. a -> Maybe a -> a
maybe' d = case _ of
  Just x -> x
  Nothing -> d

either' :: forall e a b. b -> (a -> b) -> Either e a -> b
either' d f = case _ of
  Right a -> f a
  Left _ -> d

-- | Whether the server refused with this class.
says :: String -> { status :: Int, body :: String } -> Boolean
says cls r = contains (Pattern ("\"error\":\"" <> cls <> "\"")) r.body

-- | What the client makes of a scenario's own KELs.
replayed :: World -> Either SyncRefusal Unit
replayed w = do
  vs <- traverse (\(Tuple p es) -> Tuple p <$> validateKel es) (kels w)
  map (const unit) (replayGroup w.group w.head (Map.fromFoldable vs))
