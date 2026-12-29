/-
  KelGroups.Sovereign.Locked — the running key of a group: who has it, how it
  changes, and that whoever follows a group comes to the same keys.

  The server sees the changes of key and opens none. A member opens their own
  copy, and from the key makes all the others again: so each of them judges the
  whole change alone.
-/
import KelGroups.Sovereign.Example

namespace KelGroups.Sovereign.Locked

open KelGroups.Sovereign

/-- A key of the group. -/
abbrev Key := Nat

/-- A member with the key of their own in force: who replaces theirs is another
    holder. -/
structure Holder where
  who : Ident
  own : Nat
  deriving DecidableEq, Repr

/-- The cryptography, as data and named properties. Every copy and link is made
    from keys alone, by a fixed recipe. -/
structure Locks where
  /-- Fingerprint of a key. -/
  print : Key → Nat
  /-- The copy of a key that one holder can open. -/
  copy : Key → Holder → Nat
  openCopy : Holder → Nat → Option Key
  /-- A previous key, locked with a new one. -/
  link : Key → Key → Nat
  follow : Key → Nat → Option Key
  open_copy : ∀ k h, openCopy h (copy k h) = some k
  follow_link : ∀ k j, follow k (link k j) = some j

/-- A change of key, as written in the history. -/
structure Change where
  print : Nat
  copies : List (Holder × Nat)
  /-- The place in the history of the key before, and that key, locked. -/
  back : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- A key and the place in the history of the change that brought it. -/
abbrev Held := Nat × Key

section
variable (L : Locks)

/-- What an honest member writes for a new key. -/
def Change.make (before : Option Held) (holders : List Holder) (k : Key) : Change :=
  ⟨L.print k, holders.map fun h => (h, L.copy k h), before.map fun b => (b.1, L.link k b.2)⟩

/-- A change that brings `k`: it is what the recipe makes. -/
def brings (before : Option Held) (holders : List Holder) (c : Change) (k : Key) : Bool :=
  c == Change.make L before holders k

/-- The key a holder accepts from a change: the one in their copy, when the
    whole change is what the recipe makes of it. -/
def accepts (before : Option Held) (holders : List Holder) (c : Change) (h : Holder) :
    Option Key :=
  ((c.copies.lookup h).bind (L.openCopy h)).filter (brings L before holders c)

theorem lookup_made (f : Holder → Nat) {h : Holder} :
    ∀ {hs : List Holder}, h ∈ hs → (hs.map fun x => (x, f x)).lookup h = some (f h) := by
  intro hs
  induction hs with
  | nil => intro hm; cases hm
  | cons x xs ih =>
    intro hm
    by_cases hx : h = x
    · subst hx; simp
    · have : (h == x) = false := by simpa using hx
      simp only [List.map_cons, List.lookup, this]
      exact ih ((List.mem_cons.mp hm).resolve_left hx)

/-- Each holder judges a change alone, and rightly. -/
theorem accepts_iff {before : Option Held} {hs : List Holder} {c : Change} {h : Holder}
    (hm : h ∈ hs) (k : Key) :
    accepts L before hs c h = some k ↔ brings L before hs c k = true := by
  constructor
  · intro ha
    exact (Option.filter_eq_some_iff.mp ha).2
  · intro hb
    refine Option.filter_eq_some_iff.mpr ⟨?_, hb⟩
    rw [eq_of_beq hb]
    simp only [Change.make]
    rw [lookup_made (L.copy k) hm]
    exact L.open_copy k h

/-- All who hold a copy come to the same verdict, and the same key: nobody can
    give a good copy to some and a bad one to others. -/
theorem same_verdict {before : Option Held} {hs : List Holder} {c : Change} {h h' : Holder}
    (hm : h ∈ hs) (hm' : h' ∈ hs) : accepts L before hs c h = accepts L before hs c h' :=
  Option.ext fun k => by rw [accepts_iff L hm, accepts_iff L hm']

/-- An action, as far as keys go: who must be able to read after it, and the
    change of key it brings, if any. -/
structure Entry where
  holders : List Holder
  change : Option Change

/-- The keys a member has come to have, the newest first, from a history with
    the newest entry first. `as` says which holder they are at each entry. -/
def trail (as : Nat → Holder) : List Entry → List Held
  | [] => []
  | e :: past =>
    match e.change.bind fun c =>
        accepts L (trail as past).head? e.holders c (as past.length) with
    | some k => (past.length, k) :: trail as past
    | none => trail as past

/-- The member can read after every entry of the history. -/
def Present (as : Nat → Holder) : List Entry → Prop
  | [] => True
  | e :: past => as past.length ∈ e.holders ∧ Present as past

/-- Two members who followed a history have the same keys. -/
theorem same_keys {as bs : Nat → Holder} :
    ∀ {hist : List Entry}, Present as hist → Present bs hist →
      trail L as hist = trail L bs hist := by
  intro hist
  induction hist with
  | nil => intros; rfl
  | cons e past ih =>
    intro ha hb
    have h := ih ha.2 hb.2
    simp only [trail, h]
    cases e.change with
    | none => rfl
    | some c => simp only [Option.bind_some, same_verdict L ha.1 hb.1]

theorem trail_before (as : Nat → Holder) :
    ∀ (hist : List Entry), ∀ x ∈ trail L as hist, x.1 < hist.length := by
  intro hist
  induction hist with
  | nil => intro x hx; cases hx
  | cons e past ih =>
    intro x hx
    simp only [trail] at hx
    split at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (ih x hx)
    · exact Nat.lt_succ_of_lt (ih x hx)

/-- The keys somebody finds who is given one key and its place, and goes back
    from link to link. -/
def walk : List Entry → Held → List Held
  | [], _ => []
  | e :: past, x =>
    if x.1 = past.length then
      x :: match (e.change.bind Change.back) with
        | some (i, l) => match L.follow x.2 l with
          | some j => walk past (i, j)
          | none => []
        | none => []
    else walk past x

/-- Whoever is given the present key finds all the keys the members have, and
    no other. -/
theorem newcomer_finds_all {as : Nat → Holder} :
    ∀ {hist : List Entry}, Present as hist → ∀ {x : Held} {older : List Held},
      trail L as hist = x :: older → walk L hist x = x :: older := by
  intro hist
  induction hist with
  | nil => intro _ x older h; cases h
  | cons e past ih =>
    intro hp x older h
    simp only [trail] at h
    split at h
    · rename_i k hk
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      obtain ⟨c, hc, ha⟩ := Option.bind_eq_some_iff.mp hk
      have made := eq_of_beq ((accepts_iff L hp.1 k).mp ha)
      simp only [walk, if_true, hc, Option.bind_some]
      rw [made]
      simp only [Change.make]
      cases ht : trail L as past with
      | nil => simp
      | cons y ys => simp [L.follow_link, ih hp.2 ht]
    · have : x.1 ≠ past.length :=
        Nat.ne_of_lt (trail_before L as past x (by rw [h]; exact List.mem_cons_self ..))
      simp only [walk, if_neg this]
      exact ih hp.2 h

/-! ### Somebody who was told wrong

  Whoever writes the change of key that lets somebody in can leave out keys
  that the others have. So nobody keeps to what they were told first: a member
  gathers every key they can find, from each copy of theirs back from link to
  link, and with these judges the whole history again from its start. -/

/-- The key in this member's copy, whatever the rest of the change is. -/
def mine (h : Holder) (e : Entry) : Option Key :=
  e.change.bind fun c => (c.copies.lookup h).bind (L.openCopy h)

/-- Every key a member finds, right or not. -/
def gathered (as : Nat → Holder) : List Entry → List Held
  | [] => []
  | e :: past =>
    (match mine L (as past.length) e with
      | some k => walk L (e :: past) (past.length, k)
      | none => []) ++ gathered as past

/-- The keys in force of a history, judged from its start with those one has. -/
def judged (found : List Held) : List Entry → List Held
  | [] => []
  | e :: past =>
    match e.change.bind fun c => found.find? fun x =>
        x.1 == past.length && brings L (judged found past).head? e.holders c x.2 with
    | some x => x :: judged found past
    | none => judged found past

/-- Whoever has found all the keys the members have comes to the same: other
    keys, found along with them, do no harm. -/
theorem judged_same {as : Nat → Holder} {found : List Held} :
    ∀ {hist : List Entry}, Present as hist → (∀ x ∈ trail L as hist, x ∈ found) →
      judged L found hist = trail L as hist := by
  intro hist
  induction hist with
  | nil => intros; rfl
  | cons e past ih =>
    intro hp hf
    have sub : ∀ x ∈ trail L as past, x ∈ found := by
      intro x hx
      apply hf
      simp only [trail]
      split
      · exact List.mem_cons_of_mem _ hx
      · exact hx
    have h := ih hp.2 sub
    simp only [judged, h]
    cases hc : e.change with
    | none => simp [trail, hc]
    | some c =>
      simp only [Option.bind_some]
      cases hx : found.find? fun x =>
          x.1 == past.length && brings L (trail L as past).head? e.holders c x.2 with
      | some x =>
        obtain ⟨n, j⟩ := x
        have hb := List.find?_some hx
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        obtain ⟨rfl, hb⟩ := hb
        have ha := (accepts_iff L hp.1 j).mpr hb
        simp only [trail, hc, Option.bind_some, ha]
      | none =>
        cases ha : accepts L (trail L as past).head? e.holders c (as past.length) with
        | none => simp only [trail, hc, Option.bind_some, ha]
        | some k =>
          have hm : (past.length, k) ∈ found := by
            apply hf
            simp only [trail, hc, Option.bind_some, ha]
            exact List.mem_cons_self ..
          have := List.find?_eq_none.mp hx _ hm
          simp [(accepts_iff L hp.1 k).mp ha] at this

/-- Present at every entry since a point of the history. -/
def Since (as : Nat → Holder) (early : Nat) : List Entry → Prop
  | [] => True
  | e :: since => as (early + since.length) ∈ e.holders ∧ Since as early since

theorem mine_of_accepts {before : Option Held} {e : Entry} {c : Change} {h h' : Holder} {k : Key}
    (hc : e.change = some c) (hm : h ∈ e.holders) (hm' : h' ∈ e.holders)
    (ha : accepts L before e.holders c h = some k) : mine L h' e = some k := by
  rw [same_verdict L hm hm'] at ha
  simp only [mine, hc, Option.bind_some]
  exact (Option.filter_eq_some_iff.mp ha).1

/-- One right change of key with a copy for somebody, and they find every key of
    those who were there from the beginning. -/
theorem one_right_change_finds {as bs : Nat → Holder} {e : Entry} {early : List Entry} {k : Key}
    {older : List Held} (hk : trail L as (e :: early) = (early.length, k) :: older) :
    ∀ {since : List Entry}, Present as (since ++ e :: early) →
      Since bs early.length (since ++ [e]) →
      ∀ x ∈ trail L as (since ++ e :: early), x ∈ gathered L bs (since ++ e :: early) := by
  intro since hp hb
  induction since with
  | nil =>
    intro x hx
    simp only [List.nil_append] at hp hx ⊢
    have ha : ∃ c, e.change = some c ∧
        accepts L (trail L as early).head? e.holders c (as early.length) = some k := by
      simp only [trail] at hk
      split at hk
      · rename_i j hj
        obtain ⟨c, hc, ha⟩ := Option.bind_eq_some_iff.mp hj
        obtain ⟨h1, _⟩ := List.cons.inj hk
        obtain ⟨_, rfl⟩ := Prod.mk.inj h1
        exact ⟨c, hc, ha⟩
      · have := trail_before L as early (early.length, k) (by rw [hk]; exact List.mem_cons_self ..)
        exact absurd this (Nat.lt_irrefl _)
    obtain ⟨c, hc, ha⟩ := ha
    have hm : mine L (bs early.length) e = some k :=
      mine_of_accepts L hc hp.1 (by simpa [Since] using hb) ha
    simp only [gathered, hm]
    refine List.mem_append_left _ ?_
    rw [newcomer_finds_all L hp hk, ← hk]
    exact hx
  | cons e' since ih =>
    intro x hx
    have rest := ih hp.2 hb.2
    have hl : (since ++ e :: early).length = early.length + (since ++ [e]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    simp only [List.cons_append, trail] at hx
    simp only [List.cons_append, gathered]
    split at hx
    · rename_i j hj
      obtain ⟨c, hc, ha⟩ := Option.bind_eq_some_iff.mp hj
      rcases List.mem_cons.mp hx with rfl | hx
      · have hm : mine L (bs (since ++ e :: early).length) e' = some j :=
          mine_of_accepts L hc hp.1 (hl ▸ hb.1) ha
        simp only [hm, walk, if_true]
        exact List.mem_append_left _ (List.mem_cons_self ..)
      · exact List.mem_append_right _ (rest x hx)
    · exact List.mem_append_right _ (rest x hx)

/-- One right change of key with a copy for somebody, by anybody, and from then
    on they have the keys of those who were there from the beginning, whatever
    they were told before. -/
theorem one_right_change {as bs : Nat → Holder} {e : Entry} {early : List Entry} {k : Key}
    {older : List Held} (hk : trail L as (e :: early) = (early.length, k) :: older)
    {since : List Entry} (hp : Present as (since ++ e :: early))
    (hb : Since bs early.length (since ++ [e])) :
    judged L (gathered L bs (since ++ e :: early)) (since ++ e :: early)
      = trail L as (since ++ e :: early) :=
  judged_same L hp (one_right_change_finds L hk hp hb)

/-! ## Who cannot read -/

/-- What a copy and a link do not tell to who has not the key for them. -/
structure Tight : Prop where
  open_own : ∀ {k h h' j}, L.openCopy h (L.copy k h') = some j → h = h' ∧ j = k
  follow_own : ∀ {k k' j j'}, L.follow k' (L.link k j) = some j' → k' = k ∧ j' = j

/-- The keys that some holders find together in a history, from their copies
    and from every key they have found. -/
inductive Finds (hist : List Entry) (these : Holder → Prop) : Key → Prop
  | copy {e c h b k} : e ∈ hist → e.change = some c → (h, b) ∈ c.copies → these h →
      L.openCopy h b = some k → Finds hist these k
  | link {e c i l k j} : e ∈ hist → e.change = some c → c.back = some (i, l) →
      Finds hist these k → L.follow k l = some j → Finds hist these j

/-- An entry that has nothing of these keys. -/
def Without (new : Key → Prop) (e : Entry) : Prop :=
  ∀ c, e.change = some c →
    (∀ h b k, (h, b) ∈ c.copies → L.openCopy h b = some k → ¬ new k) ∧
    (∀ i l k j, c.back = some (i, l) → L.follow k l = some j → ¬ new j)

/-- An entry whose change of key, if any, is made by the recipe from one of
    these keys, and not for some holders. -/
def NotFor (these : Holder → Prop) (new : Key → Prop) (e : Entry) : Prop :=
  (∀ h ∈ e.holders, ¬ these h) ∧
  ∀ c, e.change = some c → ∃ before k, new k ∧ c = Change.make L before e.holders k

/-- Members who are gone, all together and with everything they ever had, find
    none of the keys made after the last of them left. The same for the key of
    their own that a member replaced, in the hands of whoever stole it. -/
theorem gone_find_nothing_new (tight : Tight L) {these : Holder → Prop} {new : Key → Prop}
    {after before : List Entry} (ha : ∀ e ∈ after, NotFor L these new e)
    (hb : ∀ e ∈ before, Without L new e) {k : Key}
    (hf : Finds L (after ++ before) these k) : ¬ new k := by
  induction hf with
  | copy he hc hcopy hthese hopen =>
    rcases List.mem_append.mp he with he | he
    · obtain ⟨hn, hmade⟩ := ha _ he
      obtain ⟨bf, k', _, rfl⟩ := hmade _ hc
      obtain ⟨x, hx, heq⟩ := List.mem_map.mp hcopy
      cases heq
      exact absurd hthese (hn _ hx)
    · exact (hb _ he _ hc).1 _ _ _ hcopy hopen
  | link he hc hback _ hfollow ih =>
    rcases List.mem_append.mp he with he | he
    · obtain ⟨_, hmade⟩ := ha _ he
      obtain ⟨bf, k', hk', rfl⟩ := hmade _ hc
      cases bf with
      | none => cases hback
      | some b =>
        cases hback
        exact absurd ((tight.follow_own hfollow).1 ▸ hk') ih
    · exact (hb _ he _ hc).2 _ _ _ _ hback hfollow

end

/-! ## A witness, and an admin who deceives a newcomer -/

/-- The number locked with `a` in a box, if it was. -/
def unlock (a box : Nat) : Option Nat := (List.range (box + 1)).find? fun b => pair a b == box

theorem unlock_iff {a box b : Nat} : unlock a box = some b ↔ pair a b = box := by
  unfold unlock
  constructor
  · intro h
    have := List.find?_some h
    exact eq_of_beq this
  · rintro rfl
    cases hf : (List.range (pair a b + 1)).find? fun x => pair a x == pair a b with
    | none =>
      have := List.find?_eq_none.mp hf b (List.mem_range.mpr (Nat.lt_succ_of_le (le_pair_right a b)))
      simp at this
    | some x =>
      have hx := List.find?_some hf
      rw [(pair_inj (eq_of_beq hx)).2]

/-- A witness of the assumptions: small numbers instead of cryptography. -/
def toy : Locks where
  print k := k
  copy k h := pair (pair h.who h.own) k
  openCopy h b := unlock (pair h.who h.own) b
  link k j := pair k j
  follow k l := unlock k l
  open_copy _ _ := unlock_iff.mpr rfl
  follow_link _ _ := unlock_iff.mpr rfl

theorem toy_tight : Tight toy where
  open_own {k h h' j} e := by
    obtain ⟨a, b⟩ := pair_inj (unlock_iff.mp e)
    obtain ⟨c, d⟩ := pair_inj a
    cases h; cases h'
    subst c; subst d
    exact ⟨rfl, b⟩
  follow_own e := pair_inj (unlock_iff.mp e)

def anna : Holder := ⟨0, 0⟩
def bruno : Holder := ⟨1, 0⟩
def nina : Holder := ⟨2, 0⟩

/-- Two good changes of key; then Bruno writes one that goes on from the first,
    as if the second had not been good. -/
def deceit : List Entry :=
  [⟨[anna, bruno], some (.make toy (some (0, 1)) [anna, bruno] 3)⟩,
   ⟨[anna, bruno], some (.make toy (some (0, 1)) [anna, bruno] 2)⟩,
   ⟨[anna, bruno], some (.make toy none [anna, bruno] 1)⟩]

-- Anna does not take Bruno's change.
#guard trail toy (fun _ => anna) deceit == [(1, 2), (0, 1)]
-- Nina, whom Bruno adds and to whom he gives his key, does, and nothing in what
-- she can open tells her.
def withNina : List Entry :=
  ⟨[anna, bruno, nina], some (.make toy (some (0, 1)) [anna, bruno, nina] 3)⟩ :: deceit.tail
def keysOf (h : Holder) (hist : List Entry) : List Held := judged toy (gathered toy (fun _ => h) hist) hist
#guard keysOf anna withNina == [(1, 2), (0, 1)] && keysOf nina withNina == [(2, 3), (0, 1)]
-- The next right change of key puts her right, for good.
def righted : List Entry :=
  ⟨[anna, bruno, nina], some (.make toy (some (1, 2)) [anna, bruno, nina] 4)⟩ :: withNina
#guard keysOf nina righted == [(3, 4), (1, 2), (0, 1)] && keysOf anna righted == keysOf nina righted
-- Told right by Anna, she is not misled by Bruno after.
def misled : List Entry :=
  ⟨[anna, bruno, nina], some (.make toy (some (0, 1)) [anna, bruno, nina] 5)⟩ :: righted
#guard keysOf nina misled == keysOf anna righted

end KelGroups.Sovereign.Locked
