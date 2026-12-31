/-
  KelGroups.Sovereign.GoingBack — when somebody's own device leaves what it had
  read of a group for another history of it.

  A server put back from an older file holds fewer actions than were signed. If
  nothing was signed on it since, it is given them back (`Server.regain`) and no
  device goes back. If something was, there are two histories that are both
  signed, and one is given up. The admins say which: more than half of them sign
  that the group comes, on the history they choose. The device counts the admins
  it knew itself, not those of the history it is shown, where a few could have
  put the others out.
-/
import KelGroups.Sovereign.Fly
import KelGroups.Sovereign.Answers

namespace KelGroups.Sovereign

open KERI.Crypto

variable (C : Assumptions)

/-- What a device keeps of a group it has read, of all that it needs to judge
    another history: the last action, the admins there were, every arrival by
    the admins' own signatures that it had seen, and the last event of each
    one's own history. A change of key is an event there and no action of the
    group: the last action does not tell that it is gone. -/
structure Known where
  last : Digest
  admins : List Ident
  arrived : List Digest
  ends : List (Ident × Digest) := []

/-- What a server shows of a group: its actions, and the history of each. -/
structure Shown where
  actions : List Action
  kel : Ident → List Event

def State.shows (s : State) (gid : GroupId) : Shown := ⟨s.chain gid, s.kel⟩

/-- Whether nothing the device had read is missing from what it is shown. -/
def Known.holds (k : Known) (shown : Shown) : Bool :=
  shown.actions.any (fun a => C.digest (.ixn a) == k.last) &&
    k.ends.all fun (i, d) => (shown.kel i).any fun e => C.digest e == d

/-- Whether an action has the group arrive where it says: the signature that
    makes more than half of the admins of that history. -/
def arrives (skew : Nat) (before : List Action) (a : Action) : Bool :=
  match a.payload with
  | .come to key => (group C skew before).brings a.signer ⟨some to, key⟩
  | _ => false

/-- Who stands by an arrival: who said that the group comes there, and who has
    signed anything after it. -/
def standBy (skew : Nat) (before : List Action) (a : Action) (after : List Action) :
    List Ident :=
  (group C skew before).coming.map (·.1) ++ a.signer :: after.map (·.signer)

/-- The arrivals of a history, each with what came before and after it. -/
def arrivals (skew : Nat) : List Action → List Action → List (List Action × Action × List Action)
  | _, [] => []
  | before, a :: after =>
    (if arrives C skew before a then [(before, a, after)] else []) ++
      arrivals skew (before ++ [a]) after

/-- Of the admins the device knew, those who stand by an arrival. Whoever holds
    the device stands by it too, once they say so: they are asked. -/
def Known.behind (k : Known) (skew : Nat) (me : Ident)
    (at_ : List Action × Action × List Action) : List Ident :=
  k.admins.filter fun x =>
    x == me || (standBy C skew at_.1 at_.2.1 at_.2.2).contains x

/-- Whether the device may ask about going back to an arrival: one it had not
    seen, that more than half of the admins it knew stand by. -/
def Known.may (k : Known) (skew : Nat) (me : Ident)
    (at_ : List Action × Action × List Action) : Bool :=
  !k.arrived.contains (C.digest (.ixn at_.2.1)) &&
    decide (k.admins.length < 2 * (k.behind C skew me at_).length)

/-- The arrival a device asks about: the first it may, of the history shown. -/
def Known.asks (k : Known) (skew : Nat) (me : Ident) (shown : List Action) :
    Option Digest :=
  ((arrivals C skew [] shown).find? (k.may C skew me)).map fun at_ =>
    C.digest (.ixn at_.2.1)

/-- Whether the device takes the history it is shown: at once where nothing it
    had read is missing, and otherwise only with a yes to the arrival it asks
    about. -/
def Known.takes (k : Known) (skew : Nat) (me : Ident) (shown : Shown)
    (yes : Option Digest) : Bool :=
  k.holds C shown ||
    ((k.asks C skew me shown.actions).isSome && k.asks C skew me shown.actions == yes)

/-! ## What it promises -/

theorem arrivals_split {skew : Nat} :
    ∀ (shown before : List Action) (at_ : List Action × Action × List Action),
      at_ ∈ arrivals C skew before shown →
      before ++ shown = at_.1 ++ at_.2.1 :: at_.2.2 ∧
        arrives C skew at_.1 at_.2.1 = true := by
  intro shown
  induction shown with
  | nil => intro _ _ h; cases h
  | cons a after ih =>
    intro before at_ h
    simp only [arrivals, List.mem_append] at h
    rcases h with h | h
    · split at h
      · rename_i yes
        simp only [List.mem_singleton] at h
        subst h
        exact ⟨rfl, yes⟩
      · cases h
    · obtain ⟨e, yes⟩ := ih _ _ h
      exact ⟨by simpa using e, yes⟩

/-- A device leaves what it had read only for a history that says that the group
    arrived, by an arrival it had not seen, that more than half of the admins it
    knew itself stand by: they signed that the group comes there, or signed
    after it, or hold the device. And only once its owner says yes to it. -/
theorem goes_back_only_with_the_admins {k : Known} {skew : Nat} {me : Ident}
    {shown : Shown} {yes : Option Digest}
    (gone : k.holds C shown = false)
    (takes : k.takes C skew me shown yes = true) :
    ∃ before a after, shown.actions = before ++ a :: after ∧
      arrives C skew before a = true ∧
      yes = some (C.digest (.ixn a)) ∧
      C.digest (.ixn a) ∉ k.arrived ∧
      k.admins.length <
        2 * (k.admins.filter fun x =>
          x == me || (standBy C skew before a after).contains x).length := by
  simp only [Known.takes, gone, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at takes
  obtain ⟨some_, same⟩ := takes
  unfold Known.asks at some_ same
  cases h : (arrivals C skew [] shown.actions).find? (k.may C skew me) with
  | none => rw [h] at some_; cases some_
  | some at_ =>
    rw [h] at same
    have mem := List.mem_of_find?_eq_some h
    have may := List.find?_some h
    obtain ⟨split_, arr⟩ := arrivals_split C shown.actions [] at_ mem
    simp only [Known.may, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at may
    refine ⟨at_.1, at_.2.1, at_.2.2, by simpa using split_, arr, same.symm, ?_, may.2⟩
    intro mem'
    have : k.arrived.contains (C.digest (.ixn at_.2.1)) = true := by simpa using mem'
    rw [may.1] at this; cases this

/-- Without a yes a device keeps what it has: nothing a server shows takes it
    back. -/
theorem never_back_unasked {k : Known} {skew : Nat} {me : Ident}
    {shown : Shown} (gone : k.holds C shown = false) :
    k.takes C skew me shown none = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  obtain ⟨_, _, _, _, _, yes, _⟩ := goes_back_only_with_the_admins C gone h
  cases yes

/-- A key that somebody replaced does not come back unasked: a device that had
    read the change takes nothing that lacks it, even where every action of the
    group is there. -/
theorem a_replaced_key_stays_replaced {k : Known} {skew : Nat} {me x : Ident}
    {shown : Shown} {change : Event} (read : (x, C.digest change) ∈ k.ends)
    (gone : ∀ e ∈ shown.kel x, C.digest e ≠ C.digest change) :
    k.takes C skew me shown none = false := by
  refine never_back_unasked C (Bool.eq_false_iff.mpr fun h => ?_)
  simp only [Known.holds, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨e, he, same⟩ := List.any_eq_true.mp (h.2 _ read)
  exact gone e he (by simpa using same)

/-- Fewer than half of the admins a device knew never take it back, whatever
    they sign and with whatever server: not even where the history they made
    has put the others out. -/
theorem a_few_admins_never_take_it_back {k : Known} {skew : Nat} {me : Ident}
    {shown : Shown} {yes : Option Digest} {few : List Ident}
    (gone : k.holds C shown = false)
    (nd : k.admins.Nodup) (little : 2 * few.length ≤ k.admins.length)
    (not_me : me ∈ k.admins → me ∈ few)
    (only : ∀ before a after, shown.actions = before ++ a :: after →
      ∀ x ∈ standBy C skew before a after, x ∈ k.admins → x ∈ few) :
    k.takes C skew me shown yes = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  obtain ⟨before, a, after, split_, _, _, _, half⟩ :=
    goes_back_only_with_the_admins C gone h
  have := nodup_length_le (nd.filter (fun x =>
    x == me || (standBy C skew before a after).contains x)) (m := few) (by
      intro x hx
      obtain ⟨mem, by_⟩ := List.mem_filter.mp hx
      simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at by_
      rcases by_ with e | s
      · exact e ▸ not_me (e ▸ mem)
      · exact only before a after split_ x s mem)
  omega

/-- Where two devices that knew the same admins go back to two histories, some
    admin stands by both, or holds one of the devices. -/
theorem two_ways_back_share_an_admin {k k' : Known} {skew : Nat} {me me' : Ident}
    {at_ at' : List Action × Action × List Action}
    (same : k'.admins = k.admins) (nd : k.admins.Nodup)
    (first : k.may C skew me at_ = true) (second : k'.may C skew me' at' = true) :
    ∃ x ∈ k.admins, x ∈ k.behind C skew me at_ ∧ x ∈ k'.behind C skew me' at' := by
  simp only [Known.may, Bool.and_eq_true, decide_eq_true_eq] at first second
  have h₁ := first.2
  have h₂ := second.2
  rw [same] at h₂
  refine Classical.byContradiction fun none_ => ?_
  have sub₁ : ∀ x ∈ k.behind C skew me at_, x ∈ k.admins :=
    fun x hx => (List.mem_filter.mp hx).1
  have sub₂ : ∀ x ∈ k'.behind C skew me' at', x ∈ k.admins :=
    fun x hx => same ▸ (List.mem_filter.mp hx).1
  have all : (k.behind C skew me at_ ++ k'.behind C skew me' at').Nodup :=
    List.nodup_append.mpr ⟨nd.filter _, (same ▸ nd).filter _,
      fun x hx y hy e => none_ ⟨x, sub₁ x hx, hx, e ▸ hy⟩⟩
  have := nodup_length_le all (m := k.admins) (by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact sub₁ x hx
    · exact sub₂ x hx)
  rw [List.length_append] at this
  omega

/-! ## A server that lost actions and nobody signed since -/

/-- Given its lost actions back, a server has every action it had, in their
    place, and those that come after them, and every event of each one's own
    history: nobody who had read any of them is asked anything. -/
theorem given_back_nothing_goes {skew : Nat} {judge : Judge} {w w' : Server}
    {now : Nat} {gid : GroupId} {copy : List Op}
    (given : w.regain C skew judge now gid copy = some w') :
    w.state.chain gid <+: w'.state.chain gid ∧
      (∀ i, w.state.kel i <+: w'.state.kel i) ∧
      ∀ k : Known, ∀ me,
        (∃ a ∈ w'.state.chain gid, C.digest (.ixn a) = k.last) →
        (∀ i d, (i, d) ∈ k.ends → ∃ e ∈ w'.state.kel i, C.digest e = d) →
        k.takes C skew me (w'.state.shows gid) none = true := by
  have grows := steps_prefix C (perform_copy_steps C _ _ _ (regain_some C given).2.2.1)
  refine ⟨grows.2 gid, grows.1, fun k me ⟨a, ha, e⟩ ends => ?_⟩
  have : k.holds C (w'.state.shows gid) = true := by
    simp only [Known.holds, Bool.and_eq_true, List.all_eq_true]
    refine ⟨List.any_eq_true.mpr ⟨a, ha, by simpa using e⟩, fun (i, d) mem => ?_⟩
    obtain ⟨ev, hev, same⟩ := ends i d mem
    exact List.any_eq_true.mpr ⟨ev, hev, by simpa using same⟩
  simp [Known.takes, this]

/-- What parts from the history a server serves is not taken: which of two is
    given up is not for whoever runs the server. -/
theorem another_history_is_not_given_back {skew : Nat} {judge : Judge}
    {w : Server} {now : Nat} {gid : GroupId} {copy : List Op}
    (less : w.covered gid copy = false) :
    w.regain C skew judge now gid copy = none := by
  simp [Server.regain, less]

/-! ## A server starts over from what the admins are to choose -/

/-- Started over, a group is not served by that alone, wherever its history puts
    it: the server waits for its admins to say that it comes. -/
theorem started_over_it_waits {skew : Nat} {judge : Judge} {w w' : Server}
    {now : Nat} {here : Address} {gid : GroupId} {copy : List Op}
    (over : w.startOver C skew judge now here gid copy = some w') :
    w'.waits gid = some here ∧ w'.serves C skew gid = false := by
  have waits : w'.waits gid = some here := by
    rw [(startOver_some C over).2.2.2.2.2.2.1, upd_same]
  exact ⟨waits, waiting_not_served C waits⟩

/-- A server that holds a history of the group does not start it over: whoever
    runs it puts that away first, by hand. -/
theorem nothing_is_put_away_by_itself {skew : Nat} {judge : Judge} {w : Server}
    {now : Nat} {here : Address} {gid : GroupId} {copy : List Op}
    (held : w.state.chain gid ≠ []) :
    w.step C skew judge (.startOver now here gid copy) = w := by
  simp [Server.step, startOver_held C held]

end KelGroups.Sovereign
