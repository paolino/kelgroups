{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE RecordWildCards #-}

{- |
Module      : GroupWorld
Description : Legitimately signed membership scenarios and their oracle
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

A 'World' is a set of identities with their member KEL fixtures,
some hosted, and the hosted state reached by admitting signed
group actions one after the other through
'KelGroups.Group.admit'. Every event it holds was signed with the
identity's current keys against its current tip and the group's
current head, so it can be replayed against the store or over HTTP
in the order of 'wLog'.

The oracle is written from the specification, not from the code:
'r2' is the roster effect of requirement R2, 'd4' the first failing
check of data model D4 for an action signed by a hosted identity
against the current head (R3 and the last-admin guard), on rosters
seen as sets.
-}
module GroupWorld
    ( -- * Intents
      Intent (..)
    , intentPayload
    , intentTarget

      -- * Worlds
    , World (..)
    , worldOf
    , hostIn
    , signAt
    , sign
    , signAnchor
    , attempt
    , Open (..)
    , openOf
    , oracle
    , act
    , found
    , chainOf
    , homeIn
    , eventsOf
    , rosterOf
    , headIn

      -- * Teams
    , Team (..)
    , genTeam

      -- * Oracle
    , Sets
    , sets
    , r2
    , d4

      -- * Generated runs
    , Step (..)
    , Op (..)
    , genRun
    ) where

import Data.Aeson (Value)
import Data.Foldable (find)
import Data.List (partition)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isJust)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import GroupFixtures
    ( actWith
    , actionAnchor
    , admitNow
    , appPayload
    , approvePayload
    , genAppData
    , genMember
    , genMemberOf
    , genesisAnchor
    , genesisPayload
    , leavePayload
    , memberPayload
    , testKey
    )
import KelGroups.Address (Address)
import KelGroups.Group
    ( GroupRefusal (..)
    , Hosted (..)
    , Mutation (..)
    , Payload (Propose, Withdraw)
    , Proposal (..)
    , Roster (..)
    , chainGroup
    , encodePayload
    , proposals
    , roster
    )
import KelGroups.Group qualified as Group
import KelGroups.Kel (kelHome, replayKel)
import Keri.Event (eventDigest, eventPrefix)
import Keri.Kel (SignedEvent (..))
import MemberKelFixtures (Chain (..))
import MemberKelFixtures qualified as F
import Test.QuickCheck (Gen, chooseInt, elements, frequency)

-- --------------------------------------------------------
-- Intents
-- --------------------------------------------------------

-- | What an action means to do, in the words of R1.
data Intent
    = IGenesis
    | IAdd Text
    | IRemove Text
    | IGrant Text
    | IRevoke Text
    | ILeave
    | IApprove Text
    | -- | Take back the proposal with this id
      IWithdraw Text
    | -- | Move the group to this address
      IMoveTo Address
    | IApp Value
    deriving stock (Show, Eq)

-- | The payload of an intent in the wire form of D1.
intentPayload :: Intent -> Value
intentPayload = \case
    IGenesis -> genesisPayload
    IAdd x -> memberPayload "add" x
    IRemove x -> memberPayload "remove" x
    IGrant x -> memberPayload "grant" x
    IRevoke x -> memberPayload "revoke" x
    IMoveTo a -> encodePayload (Propose (MoveTo a testKey))
    ILeave -> leavePayload
    IApprove i -> approvePayload i
    IWithdraw i -> encodePayload (Withdraw i)
    IApp d -> appPayload d

-- | The member an intent names, if any.
intentTarget :: Intent -> Maybe Text
intentTarget = \case
    IAdd x -> Just x
    IRemove x -> Just x
    IGrant x -> Just x
    IRevoke x -> Just x
    _ -> Nothing

-- --------------------------------------------------------
-- Worlds
-- --------------------------------------------------------

-- | Identities, their KEL fixtures, and the hosted state.
data World = World
    { wIds :: Map Text F.Chain
    -- ^ every identity's KEL fixture at its current tip
    , wHosted :: Hosted
    , wLog :: [SignedEvent]
    -- ^ every hosted or admitted event, in submission order
    }

instance Show World where
    show w = "World " <> show (Map.keys (wIds w))

-- | Host the first KELs, keep the others as unhosted identities.
worldOf :: [F.Chain] -> [F.Chain] -> World
worldOf hosted unhosted =
    foldl
        (flip hostIn)
        World
            { wIds = Map.fromList [(chPrefix c, c) | c <- hosted <> unhosted]
            , wHosted = Hosted Map.empty Map.empty Map.empty Map.empty Set.empty
            , wLog = []
            }
        (map chPrefix hosted)

-- | Host an identity's KEL (inception and rotations) with the KERI rule.
hostIn :: Text -> World -> World
hostIn pfx w@World{wIds, wHosted, wLog} =
    case chEvents (fixture pfx w) of
        e : es -> case replayKel e es of
            Right kel ->
                w
                    { wHosted =
                        wHosted
                            { hostedKels = Map.insert pfx kel (hostedKels wHosted)
                            }
                    , wLog = wLog <> (e : es)
                    , wIds
                    }
            Left r -> error ("hostIn: " <> show r)
        [] -> error "hostIn: empty KEL fixture"

fixture :: Text -> World -> F.Chain
fixture pfx w =
    fromMaybe (error ("unknown identity " <> show pfx)) $
        Map.lookup pfx (wIds w)

-- | An action of @s@ in group @g@ extending @prev@.
signAt :: Text -> Text -> Text -> Intent -> World -> SignedEvent
signAt g prev s i w = case i of
    IGenesis -> fst (actWith [genesisAnchor] (fixture s w))
    _ ->
        fst (actWith [actionAnchor g prev (intentPayload i)] (fixture s w))

-- | An interaction of @s@ carrying exactly this anchor.
signAnchor :: Text -> Value -> World -> SignedEvent
signAnchor s anchor w = fst (actWith [anchor] (fixture s w))

-- | An action of @s@ in group @g@ extending its current head.
sign :: Text -> Text -> Intent -> World -> SignedEvent
sign g s i w = signAt g (fromMaybe g (headIn g w)) s i w

-- | Admit an action through 'admit'; the world it leads to, or the refusal.
attempt :: SignedEvent -> World -> Either GroupRefusal World
attempt se w = do
    (h, _) <- admitNow (wHosted w) se
    let pfx = eventPrefix (event se)
        c = fixture pfx w
    pure
        w
            { wHosted = h
            , wIds =
                Map.insert
                    pfx
                    c
                        { chEvents = chEvents c <> [se]
                        , chSn = chSn c + 1
                        , chTip = eventDigest (event se)
                        }
                    (wIds w)
            , wLog = wLog w <> [se]
            }

{- | Sign and admit; a refusal is a broken setup. A change that has
to be voted is carried through: proposed by @s@, then approved by
admins until it takes effect.
-}
act :: Text -> Text -> Intent -> World -> World
act g s i w = case i of
    IRemove _ -> decided
    IGrant _ -> decided
    IRevoke _ -> decided
    IMoveTo _ -> decided
    _ -> one s i w
  where
    one s' i' w' =
        either (error . ("setup refused: " <>) . show) id $
            attempt (sign g s' i' w') w'
    decided =
        let proposed = one s i w
        in  approved (fromMaybe g (headIn g proposed)) proposed
    approved pid w' = case find ((== pid) . openId) (openOf g w') of
        Nothing -> w'
        Just q ->
            let admins' = maybe [] (Set.toList . snd) (rosterOf g w')
                voters =
                    [ a
                    | a <- admins'
                    , a `notElem` openYes q
                    , a /= openBy q || admins' == [a]
                    ]
            in  case voters of
                    a : _ -> approved pid (one a (IApprove pid) w')
                    [] -> error "setup: a proposal nobody can approve"

-- | An open proposal, as the tests see it.
data Open = Open
    { openId :: Text
    , openBy :: Text
    , openChange :: Intent
    , openYes :: [Text]
    }
    deriving stock (Show, Eq)

-- | The open proposals of a group, oldest first.
openOf :: Text -> World -> [Open]
openOf g w =
    maybe [] (map open . proposals . chainGroup) (chainOf g w)
  where
    open Proposal{proposalId, proposer, mutation, approvals} =
        Open proposalId proposer (intentOf mutation) approvals
    intentOf = \case
        Remove x -> IRemove x
        Grant x -> IGrant x
        Revoke x -> IRevoke x
        Elect x -> IGrant x
        Configure _ -> error "openOf: no test configures"
        MoveTo a _ -> IMoveTo a
        Accept _ -> error "openOf: no test accepts a key"

-- | A genesis by @s@ and the group id it founds.
found :: Text -> World -> (Text, World)
found s w =
    let se = signAt "" "" s IGenesis w
    in  (s, either (error . show) id (attempt se w))

-- | The KEL fixture events of an identity, as hosted.
eventsOf :: Text -> World -> [SignedEvent]
eventsOf pfx = chEvents . fixture pfx

-- | The chain of a group.
chainOf :: Text -> World -> Maybe Group.Chain
chainOf g = Map.lookup g . hostedChains . wHosted

-- | The group an identity was made for, none when not hosted.
homeIn :: World -> Text -> Maybe Text
homeIn w x = kelHome <$> Map.lookup x (hostedKels (wHosted w))

-- | The roster of a group, as sets.
rosterOf :: Text -> World -> Maybe Sets
rosterOf g w = sets . roster <$> chainOf g w

-- | The head of a group.
headIn :: Text -> World -> Maybe Text
headIn g w = Group.head <$> chainOf g w

-- --------------------------------------------------------
-- Teams
-- --------------------------------------------------------

{- | A group founded by @a@: admins @a@ and @e@, plain members @b@
and @d@; @c@ made for it and hosted, not a member; @u@ and one more not
hosted; @f@ a hosted founder of no group yet, and one more not hosted.
-}
data Team = Team
    { tWorld :: World
    , tGroup :: Text
    , tA :: Text
    , tE :: Text
    , tB :: Text
    , tD :: Text
    , tC :: Text
    , tU :: Text
    , tF :: Text
    }
    deriving stock (Show)

-- | A team, its setup interleaved with zero to two app actions.
genTeam :: Gen Team
genTeam = do
    a <- genMember
    let mine = genMemberOf (chPrefix a)
    e <- mine
    b <- mine
    d <- mine
    c <- mine
    u <- mine
    f <- genMember
    others <- sequence [mine, genMember]
    d1 <- genAppData
    d2 <- genAppData
    k <- chooseInt (0, 2)
    let w0 = worldOf [a, e, b, d, c, f] (u : others)
        pa = chPrefix a
        pe = chPrefix e
        pb = chPrefix b
        pd = chPrefix d
        (g, w1) = found pa w0
        steps =
            [ (pa, IAdd pb)
            , (pa, IAdd pd)
            , (pb, IApp d1)
            , (pa, IAdd pe)
            , (pa, IGrant pe)
            , (pd, IApp d2)
            ]
        keep (s, i) = case i of
            IApp _ -> s == pb && k >= 1 || s == pd && k >= 2
            _ -> True
        w = foldl (\acc (s, i) -> act g s i acc) w1 (filter keep steps)
    pure
        Team
            { tWorld = w
            , tGroup = g
            , tA = pa
            , tE = pe
            , tB = pb
            , tD = pd
            , tC = chPrefix c
            , tU = chPrefix u
            , tF = chPrefix f
            }

-- --------------------------------------------------------
-- Oracle
-- --------------------------------------------------------

-- | Members and admins.
type Sets = (Set Text, Set Text)

-- | A roster seen as sets (D2: order is not observable).
sets :: Roster -> Sets
sets Roster{members, admins} = (Set.fromList members, Set.fromList admins)

-- | R2: the roster after a change by signer @s@ takes effect.
r2 :: Text -> Intent -> Sets -> Sets
r2 s i (ms, as) = case i of
    IGenesis -> (Set.singleton s, Set.singleton s)
    IAdd x -> (Set.insert x ms, as)
    IRemove x -> (Set.delete x ms, Set.delete x as)
    IGrant x -> (ms, Set.insert x as)
    IRevoke x -> (ms, Set.delete x as)
    IMoveTo _ -> (ms, as)
    ILeave -> (Set.delete s ms, Set.delete s as)
    IApprove _ -> (ms, as)
    IWithdraw _ -> (ms, as)
    IApp _ -> (ms, as)

{- | D4 for a non-genesis action of a hosted signer, correctly signed
against its tip and the group's head: the first failing check, from
"signer a member" on, or nothing when admissible. @Sets@ and the open
proposals are those before the action.
-}
d4
    :: (Text -> Maybe Text)
    -> Text
    -> Text
    -> Intent
    -> Sets
    -> [Open]
    -> Maybe GroupRefusal
d4 home g s i r@(ms, as) open = firstFail ((Set.member s ms, NotAMember) : rest)
  where
    admin = (Set.member s as, NotAnAdmin)
    survives x = (guardSets (r2 s x r), LastAdmin)
    member x = (Set.member x ms, TargetNotMember)
    rest = case i of
        IGenesis -> []
        IAdd x ->
            [ admin
            , (isJust (home x), MemberNotHosted)
            , (home x == Just g, MadeForAnotherGroup)
            , (not (Set.member x ms), AlreadyMember)
            ]
        IRemove x -> [admin, member x, survives i]
        IGrant x ->
            [ admin
            , member x
            , (not (Set.member x as), AlreadyAdmin)
            ]
        IRevoke x ->
            [admin, (Set.member x as, TargetNotAdmin), survives i]
        IMoveTo _ -> [admin]
        IApprove p -> case find ((== p) . openId) open of
            Nothing -> [(False, NoSuchProposal)]
            Just q ->
                [ (s `notElem` openYes q, AlreadyApproved)
                , admin
                , (s /= openBy q || Set.toList as == [s], OwnProposal)
                ]
        IWithdraw p -> case find ((== p) . openId) open of
            Nothing -> [(False, NoSuchProposal)]
            Just q -> [(s == openBy q, NotProposer)]
        ILeave -> [survives ILeave]
        IApp _ -> []
    guardSets (ms', as') = Set.null ms' || not (Set.null as')
    firstFail cs = case [r' | (ok, r') <- cs, not ok] of
        r' : _ -> Just r'
        [] -> Nothing

{- | The group after an admitted action, everybody being present: the
direct effect of an add or a leave, a new proposal or approval, and
then, one at a time, every proposal a majority of all admins has
approved. A proposer's approval counts only as the sole admin, the
admin a removal or revocation is about has no say among three or more,
and a proposal or approval lapses with its signer's admin role.
-}
oracle
    :: Text
    -> Text
    -> Intent
    -> (Sets, [Open])
    -> (Sets, [Open])
oracle actionId s i (r, open) = settle (lapsed (direct, opened))
  where
    direct = case i of
        IGenesis -> r2 s i r
        IAdd _ -> r2 s i r
        ILeave -> r2 s i r
        _ -> r
    opened = case i of
        IRemove _ -> open <> [Open actionId s i []]
        IGrant _ -> open <> [Open actionId s i []]
        IRevoke _ -> open <> [Open actionId s i []]
        IApprove p ->
            [ if openId q == p then q{openYes = openYes q <> [s]} else q
            | q <- open
            ]
        IWithdraw p -> filter ((/= p) . openId) open
        _ -> open
    lapsed (r'@(_, as), qs) =
        ( r'
        , [ q{openYes = filter (`Set.member` as) (openYes q)}
          | q <- qs
          , Set.member (openBy q) as
          ]
        )
    passes (_, as) q =
        let sole = Set.toList as == [openBy q]
            voters = case openChange q of
                IRemove x | Set.size as >= 3 -> Set.delete x as
                IRevoke x | Set.size as >= 3 -> Set.delete x as
                _ -> as
            yes =
                [ a
                | a <- Set.toList voters
                , a `elem` openYes q
                , a /= openBy q || sole
                ]
        in  not (Set.null voters)
                && length yes >= (Set.size voters + 1) `div` 2
    settle (r', qs) = case find (passes r') qs of
        Nothing -> (r', qs)
        Just q ->
            let others = filter ((/= openId q) . openId) qs
                valid =
                    d4 (const Nothing) "" (openBy q) (openChange q) r' others
                        == Nothing
            in  settle $
                    if valid
                        then lapsed (r2 (openBy q) (openChange q) r', others)
                        else (r', others)

-- --------------------------------------------------------
-- Generated runs
-- --------------------------------------------------------

-- | One generated step and the worlds around it.
data Step = Step
    { stBefore :: World
    , stOp :: Op
    , stAfter :: World
    }
    deriving stock (Show)

-- | What a step did.
data Op
    = -- | An identity's KEL hosted
      HostOp Text
    | -- | An action of a signer in a group, and its admission
      ActOp
        { opGroup :: Text
        , opSigner :: Text
        , opIntent :: Intent
        , opResult :: Either GroupRefusal ()
        }
    deriving stock (Show)

{- | A sequence of @n@ steps from a world: hostings of unhosted
identities, geneses, and actions of every payload by hosted
identities (members and admins or not) naming hosted and unhosted
targets, each signed against the current tips and heads and
submitted to 'admit'.
-}
genRun :: Int -> World -> Gen [Step]
genRun n w
    | n <= 0 = pure []
    | otherwise = do
        let ids = Map.keys (wIds w)
            hostedIds = Map.keys (hostedKels (wHosted w))
            unhosted = filter (`notElem` hostedIds) ids
            groups = Map.keys (hostedChains (wHosted w))
            -- a group with more members sees more actions
            weighed g =
                ( 1 + maybe 0 (Set.size . fst) (rosterOf g w)
                , pure g
                )
        pick <-
            frequency $
                [(1, Left <$> elements unhosted) | not (null unhosted)]
                    <> [(1, pure (Right Nothing))]
                    <> [ (20, Right . Just <$> frequency (map weighed groups))
                       | not (null groups)
                       ]
        (op, w') <- case pick of
            Left pfx -> pure (HostOp pfx, hostIn pfx w)
            Right Nothing -> do
                let founders = [x | x <- hostedIds, homeIn w x == Just x]
                s <- frequency [(3, elements founders), (1, elements hostedIds)]
                let se = signAt "" "" s IGenesis w
                pure $ acted s s IGenesis se
            Right (Just g) -> do
                let (ms, as) = fromMaybe (Set.empty, Set.empty) (rosterOf g w)
                s <-
                    frequency $
                        [(4, elements (Set.toList as)) | not (Set.null as)]
                            <> [(3, elements (Set.toList ms)) | not (Set.null ms)]
                            <> [(1, elements hostedIds)]
                x <-
                    frequency $
                        [(3, elements (Set.toList ms)) | not (Set.null ms)]
                            <> [(2, elements (Set.toList as)) | not (Set.null as)]
                            <> [(2, elements ids)]
                            <> [(2, elements unhosted) | not (null unhosted)]
                            <> [(1, pure s)]
                -- an add names somebody made for the group, or for another, or anybody
                let newcomers = [n' | n' <- hostedIds, Set.notMember n' ms]
                    (ours, others) = partition ((== Just g) . homeIn w) newcomers
                y <-
                    frequency $
                        [(3, elements ours) | not (null ours)]
                            <> [(1, elements others) | not (null others)]
                            <> [(2, pure x)]
                d <- genAppData
                i <-
                    elements
                        ( [IAdd y, IRemove x, IGrant x, IRevoke x, ILeave, IApp d]
                            <> [IApprove (openId q) | q <- openOf g w, _ <- [1 :: Int .. 4]]
                            <> [IWithdraw (openId q) | q <- openOf g w]
                        )
                pure $ acted g s i (sign g s i w)
        (Step w op w' :) <$> genRun (n - 1) w'
  where
    acted g s i se =
        let result = attempt se w
        in  ( ActOp
                { opGroup = g
                , opSigner = s
                , opIntent = i
                , opResult = () <$ result
                }
            , either (const w) id result
            )
