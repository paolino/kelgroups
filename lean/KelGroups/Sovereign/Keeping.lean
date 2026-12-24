/-
  KelGroups.Sovereign.Keeping — when an action has to bring a new key: what the
  server asks, which opens nothing, and what an honest member's program writes.

  The server knows for whom the last change of key was made. It asks for a new
  one whenever those who should read are others: somebody came, left, was
  removed or replaced the key of their own. Whether the last change was good
  only the members can tell, and an honest member's program brings another when
  it was not.
-/
import KelGroups.Sovereign.Locked

namespace KelGroups.Sovereign.Locked

/-! ## The server -/

/-- For whom the last recorded change of key was made; newest entry first. -/
def madeFor : List Entry → Option (List Holder)
  | [] => none
  | e :: past =>
    match e.change with
    | some c => some (c.copies.map (·.1))
    | none => madeFor past

/-- What the server asks of an action: a change of key has a copy for each of
    those who should read and for nobody else, and may be missing only when the
    last one was made for the same. -/
def takes (past : List Entry) (e : Entry) : Bool :=
  match e.change with
  | some c => c.copies.map (·.1) == e.holders
  | none => madeFor past == some e.holders

/-- A history the server recorded. -/
def Taken : List Entry → Prop
  | [] => True
  | e :: past => takes past e = true ∧ Taken past

/-- After every recorded action, the last change of key was made for exactly
    those who should read. -/
theorem made_for_present {e : Entry} {past : List Entry} (h : Taken (e :: past)) :
    madeFor (e :: past) = some e.holders := by
  have ht := h.1
  unfold takes at ht
  unfold madeFor
  cases hc : e.change with
  | some c => rw [hc] at ht; simp only [eq_of_beq ht]
  | none => rw [hc] at ht; exact eq_of_beq ht

/-! ## A member's program -/

section
variable (L : Locks)

/-- The key of the last recorded change, when that change was good. -/
def current (as : Nat → Holder) : List Entry → Option Key
  | [] => none
  | e :: past =>
    match e.change with
    | some c => accepts L (trail L as past).head? e.holders c (as past.length)
    | none => current as past

/-- An action with a new key `k` for these holders. -/
def renew (as : Nat → Holder) (past : List Entry) (holders : List Holder) (k : Key) : Entry :=
  ⟨holders, some (Change.make L (trail L as past).head? holders k)⟩

/-- What an honest member's program writes, and the key it locks with: the key
    of the last change if that was good and for the same people, otherwise the
    new key `k`. -/
def write (as : Nat → Holder) (past : List Entry) (holders : List Holder) (k : Key) :
    Entry × Key :=
  match current L as past with
  | some j =>
    if madeFor past = some holders then (⟨holders, none⟩, j)
    else (renew L as past holders k, k)
  | none => (renew L as past holders k, k)

theorem write_cases (as : Nat → Holder) (past : List Entry) (holders : List Holder) (k : Key) :
    (∃ j, current L as past = some j ∧ madeFor past = some holders ∧
      write L as past holders k = (⟨holders, none⟩, j)) ∨
    write L as past holders k = (renew L as past holders k, k) := by
  unfold write
  cases hc : current L as past with
  | none => exact .inr rfl
  | some j =>
    by_cases hm : madeFor past = some holders
    · exact .inl ⟨j, rfl, hm, by simp [hm]⟩
    · exact .inr (by simp [hm])

theorem copies_made (before : Option Held) (holders : List Holder) (k : Key) :
    (Change.make L before holders k).copies.map (·.1) = holders := by
  simp [Change.make, Function.comp_def]

/-- The server takes what an honest member writes, whatever was written before
    and whoever is gone or silent: nobody can stop the group with keys. -/
theorem honest_taken (as : Nat → Holder) (past : List Entry) (holders : List Holder) (k : Key) :
    takes past (write L as past holders k).1 = true := by
  rcases write_cases L as past holders k with ⟨j, _, hm, hw⟩ | hw
  · rw [hw]; simp [takes, hm]
  · rw [hw]; simp [takes, renew, copies_made]

/-- A good last change brought the newest key a member has. -/
theorem current_newest {as : Nat → Holder} :
    ∀ {past : List Entry} {j : Key}, current L as past = some j →
      ∃ i older, trail L as past = (i, j) :: older := by
  intro past
  induction past with
  | nil => intro j h; cases h
  | cons e past ih =>
    intro j h
    unfold current at h
    cases hc : e.change with
    | none =>
      rw [hc] at h
      obtain ⟨i, older, ht⟩ := ih h
      exact ⟨i, older, by simp [trail, hc, ht]⟩
    | some c =>
      rw [hc] at h
      exact ⟨past.length, trail L as past, by simp only [trail, hc, Option.bind_some, h]⟩

/-- Every member who can read after it has, as their newest key, the one an
    honest action is locked with. -/
theorem honest_is_read {as bs : Nat → Holder} {past : List Entry} {holders : List Holder}
    {k : Key} (ha : Present as past) (hb : Present bs past) (hm : bs past.length ∈ holders) :
    ∃ i older, trail L bs ((write L as past holders k).1 :: past) =
      (i, (write L as past holders k).2) :: older := by
  have hs := same_keys L ha hb
  rcases write_cases L as past holders k with ⟨j, hj, _, hw⟩ | hw
  · obtain ⟨i, older, ht⟩ := current_newest L hj
    rw [hw]
    exact ⟨i, older, by simp [trail, ← hs, ht]⟩
  · rw [hw]
    refine ⟨past.length, trail L bs past, ?_⟩
    have := (accepts_iff L (before := (trail L bs past).head?)
      (c := Change.make L (trail L bs past).head? holders k) hm k).mpr (by simp [brings])
    simp only [trail, renew, hs, Option.bind_some, this]

theorem current_made {as : Nat → Holder} :
    ∀ {past : List Entry} {j : Key} {holders : List Holder}, current L as past = some j →
      madeFor past = some holders →
      ∃ e ∈ past, ∃ before, e.change = some (Change.make L before holders j) := by
  intro past
  induction past with
  | nil => intro j hs h; cases h
  | cons e past ih =>
    intro j hs h hm
    unfold current at h
    unfold madeFor at hm
    cases hc : e.change with
    | none =>
      rw [hc] at h hm
      obtain ⟨e', he, h'⟩ := ih h hm
      exact ⟨e', List.mem_cons_of_mem _ he, h'⟩
    | some c =>
      rw [hc] at h hm
      have made := eq_of_beq (Option.filter_eq_some_iff.mp h).2
      have : e.holders = hs := by
        have := Option.some.inj hm
        rw [made, copies_made] at this
        exact this
      subst this
      exact ⟨e, List.mem_cons_self .., _, by rw [hc, made]⟩

/-- An honest action is locked with a key that was made for exactly those who
    should read it: who was removed, or an old key of a member, is not among
    them, also after somebody wrote a change that was not good. -/
theorem honest_only_for_present (as : Nat → Holder) (past : List Entry) (holders : List Holder)
    (k : Key) :
    ∃ e ∈ (write L as past holders k).1 :: past, ∃ before,
      e.change = some (Change.make L before holders (write L as past holders k).2) := by
  rcases write_cases L as past holders k with ⟨j, hj, hm, hw⟩ | hw
  · obtain ⟨e, he, h⟩ := current_made L hj hm
    rw [hw]
    exact ⟨e, List.mem_cons_of_mem _ he, h⟩
  · rw [hw]
    exact ⟨_, List.mem_cons_self .., _, rfl⟩

/-! ## Who came later -/

/-- The keys of a member who came after some history and was told which keys it
    had, from the entries recorded since. -/
def trailOn (told : List Held) (early : Nat) (as : Nat → Holder) : List Entry → List Held
  | [] => told
  | e :: since =>
    match e.change.bind fun c =>
        accepts L (trailOn told early as since).head? e.holders c (as (early + since.length)) with
    | some k => (early + since.length, k) :: trailOn told early as since
    | none => trailOn told early as since

/-- Who came later and was told the truth goes on with the same keys as who was
    there from the beginning, change after change: good for one, good for all. -/
theorem told_right_same_keys {as bs : Nat → Holder} {early : List Entry} :
    ∀ {since : List Entry}, Present as (since ++ early) →
      (∀ n e rest, since = n ++ e :: rest → bs (early.length + rest.length) ∈ e.holders) →
      trailOn L (trail L as early) early.length bs since = trail L as (since ++ early) := by
  intro since
  induction since with
  | nil => intros; rfl
  | cons e since ih =>
    intro ha hb
    have h := ih ha.2 fun n e' rest hr => hb (e :: n) e' rest (by rw [hr]; rfl)
    have hl : (since ++ early).length = early.length + since.length := by
      rw [List.length_append, Nat.add_comm]
    have hme := hb [] e since rfl
    have hhim : as (early.length + since.length) ∈ e.holders := hl ▸ ha.1
    show _ = trail L as (e :: (since ++ early))
    simp only [trailOn, trail, h, hl]
    cases e.change with
    | none => rfl
    | some c => simp only [Option.bind_some, same_verdict L hme hhim]; rfl

end

/-! ## Bruno is removed, and Carla tries to keep him reading -/

def carla : Holder := ⟨3, 0⟩

/-- Bruno is gone; Carla brings a change with a copy that opens nothing. -/
def removed : List Entry :=
  [⟨[anna, carla], some ⟨2, [(anna, 0), (carla, toy.copy 2 carla)], some (0, toy.link 2 1)⟩⟩,
   ⟨[anna, bruno, carla], some (.make toy none [anna, bruno, carla] 1)⟩]

-- The server cannot tell, and takes it.
#guard removed.head?.all (takes removed.tail)
-- An action that brings no key after a removal is refused, and one that leaves
-- somebody out.
#guard !takes removed.tail ⟨[anna, carla], none⟩
#guard !takes removed.tail ⟨[anna, carla], some (.make toy (some (0, 1)) [carla] 2)⟩
-- The key Bruno has is still the newest for Anna, and her program does not use it.
#guard trail toy (fun _ => anna) removed == [(0, 1)]
#guard current toy (fun _ => anna) removed == none
#guard (write toy (fun _ => anna) removed [anna, carla] 5).2 == 5
#guard trail toy (fun _ => carla)
    ((write toy (fun _ => anna) removed [anna, carla] 5).1 :: removed) == [(2, 5), (0, 1)]
-- With a good change for the same people, nothing new is brought.
def after : List Entry := (write toy (fun _ => anna) removed [anna, carla] 5).1 :: removed
#guard (write toy (fun _ => anna) after [anna, carla] 6).1.change == none
#guard (write toy (fun _ => anna) after [anna, carla] 6).2 == 5

end KelGroups.Sovereign.Locked
