-- | Legitimately signed group scenarios and their oracle. A `World` holds
-- | identities with their KELs, one group, its head and the actions
-- | signed into it in order. `act` signs an action of an identity
-- | against the current head on its current tip and appends it, without
-- | judging it: the scenario decides what is legal. A voted change
-- | (remove, grant, revoke) is a proposal and, when it is legal, the
-- | approvals a majority of all admins needs, so it has taken effect when
-- | `act` returns. Every action of a world carries the world's time and
-- | nobody falls silent. The expected roster is kept as sets by the effect
-- | of each change, written here from the specification, not from the
-- | client.
module Test.World
  ( World
  , Intent(..)
  , Logged
  , found
  , foundAt
  , act
  , sign
  , actAt
  , rotateIn
  , ident
  , kels
  , kelsWithout
  , genTeam
  , genTeamAt
  , Team
  , genRun
  , Pair
  , foundAlso
  , onOne
  , onTwo
  , genPair
  , signerOf
  ) where

import Prelude

import Data.Argonaut.Core (Json, fromString)
import Data.Array as Array
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import JS.BigInt (BigInt)
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import KelGroups.Client.Group (Signer)
import Keri.Kel (SignedEvent)
import Test.Fixtures
  ( Ident
  , actionAnchor
  , addP
  , appP
  , approveP
  , digestOf
  , genKeys
  , genesisAnchorAt
  , grantM
  , incept
  , interact
  , leaveP
  , proposeP
  , removeM
  , revokeM
  , rotate
  , testTime
  )
import Test.QuickCheck.Gen (Gen, chooseInt, elements)
import Data.Array.NonEmpty as NEA

-- | What an action means to do.
data Intent
  = IAdd String
  | IRemove String
  | IGrant String
  | IRevoke String
  | ILeave
  | IApp Json

-- | An action as signed into the world.
type Logged = { signer :: String, digest :: String, event :: SignedEvent }

type World =
  { ids :: Map String Ident
  , group :: String
  , time :: BigInt
  , head :: String
  , log :: Array Logged
  , members :: Set String
  , admins :: Set String
  }

ident :: String -> World -> Maybe Ident
ident pfx w = Map.lookup pfx w.ids

-- | A group founded by the first identity; every identity hosted.
found :: Ident -> Array Ident -> World
found = foundAt testTime

-- | The same, signing at this time.
foundAt :: BigInt -> Ident -> Array Ident -> World
foundAt time founder others =
  let
    Tuple se founder' = interact [ genesisAnchorAt time ] founder
    g = digestOf se
  in
    { ids: Map.fromFoldable
        (map (\i -> Tuple i.prefix i) (Array.cons founder' others))
    , group: g
    , time
    , head: g
    , log: [ { signer: founder.prefix, digest: g, event: se } ]
    , members: Set.singleton founder.prefix
    , admins: Set.singleton founder.prefix
    }

-- | The mutation a voted intent proposes.
mutationOf :: Intent -> Maybe Json
mutationOf = case _ of
  IRemove x -> Just (removeM x)
  IGrant x -> Just (grantM x)
  IRevoke x -> Just (revokeM x)
  _ -> Nothing

payloadOf :: Intent -> Json
payloadOf i = case i of
  IAdd x -> addP x
  ILeave -> leaveP
  IApp d -> appP d
  _ -> case mutationOf i of
    Just m -> proposeP m
    Nothing -> leaveP

-- | Whether an admin's proposal of this change can be carried through.
votable :: String -> Intent -> World -> Boolean
votable s i w =
  Set.member s w.admins && case i of
    IRemove x -> Set.member x w.members && guarded
    IGrant x -> Set.member x w.members && not (Set.member x w.admins)
    IRevoke x -> Set.member x w.admins && guarded
    _ -> false
  where
  after = effect s i w
  guarded = Set.isEmpty after.members || not (Set.isEmpty after.admins)

-- | The effect of an admitted action, on sets.
effect :: String -> Intent -> World -> World
effect s i w = case i of
  IAdd x -> w { members = Set.insert x w.members }
  IRemove x -> w { members = Set.delete x w.members, admins = Set.delete x w.admins }
  IGrant x -> w { admins = Set.insert x w.admins }
  IRevoke x -> w { admins = Set.delete x w.admins }
  ILeave -> w { members = Set.delete s w.members, admins = Set.delete s w.admins }
  IApp _ -> w

-- | Sign an action of `s` against the head and append it.
act :: String -> Intent -> World -> World
act s i w = actAt w.head s i w

-- | Sign an action of `s` extending `prev` (not necessarily the head)
-- | and append it to the signer's KEL; the head becomes this action and
-- | the oracle applies its effect.
actAt :: String -> String -> Intent -> World -> World
actAt prev s i w = case mutationOf i of
  Nothing -> effect s i (sign prev s (payloadOf i) w)
  Just _
    | votable s i w ->
        let
          proposed = sign prev s (payloadOf i) w
          n = Set.size w.admins
          -- with three or more, the admin concerned has no say
          say = case i of
            IRemove x | n >= 3 -> Set.delete x w.admins
            IRevoke x | n >= 3 -> Set.delete x w.admins
            _ -> w.admins
          others = Array.filter (_ /= s) (Set.toUnfoldable say)
          voters = if n == 1 then [ s ] else Array.take ((Set.size say + 1) / 2) others
          voted = foldl (\v x -> sign v.head x (approveP proposed.head) v) proposed voters
        in
          effect s i voted
    | otherwise -> sign prev s (payloadOf i) w

-- | Sign one action extending `prev` and append it; no effect.
sign :: String -> String -> Json -> World -> World
sign prev s payload w = case ident s w of
  Nothing -> w
  Just id ->
    let
      Tuple se id' = interact [ actionAnchor w.time w.group prev payload ] id
    in
      w
        { ids = Map.insert s id' w.ids
        , head = digestOf se
        , log = Array.snoc w.log { signer: s, digest: digestOf se, event: se }
        }

-- | Rotate an identity's keys.
rotateIn :: String -> World -> Gen World
rotateIn s w = case ident s w of
  Nothing -> pure w
  Just id -> do
    ks <- genKeys
    let Tuple _ id' = rotate ks id
    pure w { ids = Map.insert s id' w.ids }

-- | Every identity's KEL, by prefix.
kels :: World -> Array (Tuple String (Array SignedEvent))
kels w = map (\(Tuple p id) -> Tuple p id.events) (Map.toUnfoldable w.ids)

-- | Every KEL but those of these prefixes.
kelsWithout :: Array String -> World -> Array (Tuple String (Array SignedEvent))
kelsWithout ps w = Array.filter (\(Tuple p _) -> not (Array.elem p ps)) (kels w)

-- | A group founded by `a`, with `b` added as a plain member; `c` and
-- | `u` hosted outside it.
type Team = { world :: World, a :: String, b :: String, c :: String, u :: String }

genTeam :: Gen Team
genTeam = genTeamAt testTime

-- | The same team, signing at this time.
genTeamAt :: BigInt -> Gen Team
genTeamAt time = do
  a <- incept <$> genKeys <*> genKeys
  b <- incept <$> genKeys <*> genKeys
  c <- incept <$> genKeys <*> genKeys
  u <- incept <$> genKeys <*> genKeys
  let w = act a.prefix (IAdd b.prefix) (foundAt time a [ b, c, u ])
  pure { world: w, a: a.prefix, b: b.prefix, c: c.prefix, u: u.prefix }

-- | `n` legal steps: actions by members that the rule admits, and
-- | rotations of any identity.
genRun :: Int -> World -> Gen World
genRun n w
  | n <= 0 = pure w
  | otherwise =
      do
        let
          everyone = Array.fromFoldable (Map.keys w.ids)
          ms = Array.fromFoldable w.members
          as = Array.fromFoldable w.admins
          nonMembers = Array.filter (\x -> not (Set.member x w.members)) everyone
          plain = Array.filter (\x -> not (Set.member x w.admins)) ms
          guardAfter s i = guardOk (effect s i w)
          candidates = Array.concat
            [ do
                s <- as
                x <- nonMembers
                pure (Tuple s (IAdd x))
            , do
                s <- as
                x <- ms
                if guardAfter s (IRemove x) then pure (Tuple s (IRemove x)) else []
            , do
                s <- as
                x <- plain
                pure (Tuple s (IGrant x))
            , do
                s <- as
                x <- as
                if guardAfter s (IRevoke x) then pure (Tuple s (IRevoke x)) else []
            , do
                s <- ms
                if guardAfter s ILeave then pure (Tuple s ILeave) else []
            , do
                s <- ms
                pure (Tuple s (IApp (fromString s)))
            ]
        k <- chooseInt 0 4
        w' <- case NEA.fromArray candidates, NEA.fromArray everyone of
          Just cs, _ | k > 0 -> do
            Tuple s i <- elements cs
            pure (act s i w)
          _, Just es -> do
            s <- elements es
            rotateIn s w
          _, _ -> pure w
        genRun (n - 1) w'
      where
      guardOk v = Set.isEmpty v.members || not (Set.isEmpty v.admins)

-- | Two groups over the same identities: `one` and `two` hold the same
-- | KELs, each its own group, head, log and roster.
type Pair = { one :: World, two :: World }

-- | A second group founded by `s` over the identities of `w`.
foundAlso :: String -> World -> Pair
foundAlso s w = case ident s w of
  Nothing -> { one: w, two: w }
  Just id ->
    let
      Tuple se id' = interact [ genesisAnchorAt w.time ] id
      g = digestOf se
      ids = Map.insert s id' w.ids
    in
      { one: w { ids = ids }
      , two:
          { ids
          , group: g
          , time: w.time
          , head: g
          , log: [ { signer: s, digest: g, event: se } ]
          , members: Set.singleton s
          , admins: Set.singleton s
          }
      }

-- | Act in the first group; the second sees the same KELs after.
onOne :: (World -> Gen World) -> Pair -> Gen Pair
onOne f p = do
  one <- f p.one
  pure { one, two: p.two { ids = one.ids } }

-- | Act in the second group; the first sees the same KELs after.
onTwo :: (World -> Gen World) -> Pair -> Gen Pair
onTwo f p = do
  two <- f p.two
  pure { one: p.one { ids = two.ids }, two }

-- | A team whose `b` founds a second group adding `a`, then `n` legal
-- | steps interleaved between the two groups.
genPair :: Int -> Gen { team :: Team, pair :: Pair }
genPair n = do
  t <- genTeam
  let p0 = foundAlso t.b t.world
  p1 <- onTwo (pure <<< act t.b (IAdd t.a)) p0
  let
    go k p
      | k <= 0 = pure p
      | otherwise = do
          side <- chooseInt 0 1
          p' <- if side == 0 then onOne (genRun 1) p else onTwo (genRun 1) p
          go (k - 1) p'
  pair <- go n p1
  pure { team: t, pair }

-- | The signer of an identity: its prefix and its first current key.
signerOf :: String -> World -> Maybe Signer
signerOf pfx w = do
  id <- ident pfx w
  kp <- Array.head id.current.pairs
  pure { prefix: pfx, secretKey: kp.secretKey }
