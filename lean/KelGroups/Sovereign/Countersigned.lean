/-
  KelGroups.Sovereign.Countersigned — more than half of the admins have signed
  for the keys a newcomer received.

  One admin lets somebody in, and hands them the key. Nobody signs anything more
  for it: whatever an admin does next is locked with the key that admin has, and
  signed. If it opens with the key the newcomer has, that admin signed for it.
  The newcomer is held back in nothing; they are told how many have signed.

  * Who counts: the admins there are, and who signed as an admin and is one no
    more. A silent admin counts as one who has not signed. The newcomer's own word
    says nothing to them.
  * It is enough when more have signed than have not, once: the newcomer has then
    every key, whatever comes after.
  * An admin who finds the key wrong writes a right one with their next action, and
    this puts the newcomer right (`one_honest_word`). The word of whoever wrote the
    wrong one no longer counts then.
-/
import KelGroups.Sovereign.Keeping

namespace KelGroups.Sovereign.Locked

/-- A recorded action, as far as signing for keys goes. -/
structure Word where
  entry : Entry
  signer : Ident
  /-- The admins there are after it. -/
  admins : List Ident
  /-- The key it is locked with, if it has something locked. -/
  lock : Option Key

def entries (h : List Word) : List Entry := h.map Word.entry

section
variable (L : Locks)

/-- The key in force after a history, for who has found these keys. -/
def inForce (found : List Held) (h : List Word) : Option Key :=
  (judged L found (entries h)).head?.map (·.2)

/-- The action opens with the key the reader has in force there, and an admin
    signed it. -/
def signsFor (found : List Held) (past : List Word) (w : Word) : Bool :=
  w.lock.isSome && w.lock == inForce L found (w :: past) && w.admins.contains w.signer

/-- The admins who have signed for the keys since somebody came, each once. -/
def signed (me : Ident) (found : List Held) (early : List Word) : List Word → List Ident
  | [] => []
  | w :: since =>
    let before := signed me found early since
    if signsFor L found (since ++ early) w && w.signer != me && !before.contains w.signer
    then w.signer :: before else before

/-- The other admins who have not. -/
def missing (me : Ident) (have_ admins : List Ident) : List Ident :=
  admins.filter fun x => x != me && !have_.contains x

/-- More have signed than have not, when the last of these actions was recorded. -/
def enough (me : Ident) (found : List Held) (early : List Word) : List Word → Bool
  | [] => false
  | w :: since =>
    let have_ := signed L me found early (w :: since)
    decide ((missing me have_ w.admins).length < have_.length)

theorem signed_nodup (me : Ident) (found : List Held) (early : List Word) :
    ∀ since : List Word, (signed L me found early since).Nodup := by
  intro since
  induction since with
  | nil => exact List.nodup_nil
  | cons w since ih =>
    simp only [signed]
    split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact List.nodup_cons.mpr ⟨fun hm => by simp [hm] at h, ih⟩
    · exact ih

theorem signed_wrote {me x : Ident} {found : List Held} {early : List Word} :
    ∀ {since : List Word}, x ∈ signed L me found early since →
      ∃ later w before, since = later ++ w :: before ∧ w.signer = x := by
  intro since
  induction since with
  | nil => intro h; cases h
  | cons w since ih =>
    intro h
    simp only [signed] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨[], w, since, rfl, rfl⟩
      · obtain ⟨l, v, b, rfl, hv⟩ := ih h
        exact ⟨w :: l, v, b, rfl, hv⟩
    · obtain ⟨l, v, b, rfl, hv⟩ := ih h
      exact ⟨w :: l, v, b, rfl, hv⟩

/-! ## What a word of somebody honest does -/

/-- After an honest action the last change of key is a good one. -/
theorem honest_current {as : Nat → Holder} {past : List Entry} {holders : List Holder} {k : Key}
    (hm : as past.length ∈ holders) :
    current L as ((write L as past holders k).1 :: past) = some (write L as past holders k).2 := by
  rcases write_cases L as past holders k with ⟨j, hj, _, hw⟩ | hw
  · rw [hw]; simpa [current] using hj
  · rw [hw]
    simp only [current, renew]
    exact (accepts_iff L hm k).mpr (by simp [brings])

/-- Where the last change of key is good, it is one of those since any change. -/
theorem good_since {as : Nat → Holder} {e : Entry} {early : List Entry}
    (he : e.change.isSome) : ∀ {since : List Entry} {j : Key},
      current L as (since ++ e :: early) = some j →
      ∃ s good before older, since ++ [e] = s ++ good :: before ∧
        since ++ e :: early = s ++ good :: (before ++ early) ∧
        trail L as (good :: (before ++ early)) = ((before ++ early).length, j) :: older := by
  have at_change : ∀ {e : Entry} {past : List Entry} {j : Key}, e.change.isSome →
      current L as (e :: past) = some j →
      trail L as (e :: past) = (past.length, j) :: trail L as past := by
    intro e past j he h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp he
    simp only [current, hc] at h
    simp only [trail, hc, Option.bind_some, h]
  intro since
  induction since with
  | nil => intro j h; exact ⟨[], e, [], _, rfl, rfl, at_change he h⟩
  | cons x since ih =>
    intro j h
    cases hx : x.change with
    | some c => exact ⟨[], x, since ++ [e], _, rfl, by simp, by
        simpa using at_change (by simp [hx]) h⟩
    | none =>
      simp only [List.cons_append, current, hx] at h
      obtain ⟨s, g, b, o, h1, h2, h3⟩ := ih h
      exact ⟨x :: s, g, b, o, by simp [h1], by simp [h2], h3⟩

theorem since_drop {bs : Nat → Holder} : ∀ {a b : List Entry} {n : Nat},
    Since bs n (a ++ b) → Since bs n b := by
  intro a
  induction a with
  | nil => intro b n h; exact h
  | cons x a ih => intro b n h; exact ih h.2

theorem since_later {bs : Nat → Holder} {b : List Entry} {n : Nat} : ∀ {a : List Entry},
    Since bs n (a ++ b) → Since bs (n + b.length) a := by
  intro a
  induction a with
  | nil => intro _; trivial
  | cons x a ih =>
    intro h
    refine ⟨?_, ih h.2⟩
    have h1 : bs (n + (a ++ b).length) ∈ x.holders := h.1
    rwa [List.length_append, show n + (a.length + b.length) = n + b.length + a.length by omega]
      at h1

/-- One action of somebody honest, after a newcomer was let in with a change of
    key, and the newcomer finds every key of those who were there from the
    beginning, now and after anything that is written later. -/
theorem one_honest_word {as bs : Nat → Holder} {e : Entry} {early since later : List Entry}
    {j : Key} (he : e.change.isSome) (hc : current L as (since ++ e :: early) = some j)
    (hp : Present as (later ++ (since ++ e :: early)))
    (hb : Since bs early.length (later ++ (since ++ [e]))) :
    ∀ x ∈ trail L as (later ++ (since ++ e :: early)),
      x ∈ gathered L bs (later ++ (since ++ e :: early)) := by
  obtain ⟨s, g, b, o, h1, h2, h3⟩ := good_since L he hc
  have eq : later ++ (since ++ e :: early) = (later ++ s) ++ g :: (b ++ early) := by
    rw [h2, List.append_assoc]
  rw [eq] at hp ⊢
  refine one_right_change_finds L h3 hp ?_
  have hb' : Since bs early.length (((later ++ s) ++ [g]) ++ b) := by
    have : later ++ (since ++ [e]) = ((later ++ s) ++ [g]) ++ b := by simp [h1]
    rwa [this] at hb
  have := since_later hb'
  rwa [List.length_append, Nat.add_comm]

/-! ## The majority -/

/-- What whoever signs honestly writes: what their program makes from the keys of
    those who were there from the beginning. -/
def Honest (as : Nat → Holder) (past : List Word) (w : Word) : Prop :=
  ∃ k, (w.entry, w.lock) =
    ((write L as (entries past) w.entry.holders k).1,
      some (write L as (entries past) w.entry.holders k).2)

/-- Those who can be asked: who has signed, and the others who are admins. -/
def asked (me : Ident) (found : List Held) (early : List Word) (admins : List Ident)
    (since : List Word) : List Ident :=
  let have_ := signed L me found early since
  have_ ++ missing me have_ admins

/-- More than half of the admins have signed, at some moment since the newcomer was
    let in, and at most half of them would sign for what is false: then the newcomer
    has the keys of those who were there from the beginning, from then on. The
    signatures are counted by what the newcomer found, right or not. -/
theorem majority_signed_keys_right {as bs : Nat → Holder} {me : Ident} {found : List Held}
    {let_ w : Word} {early since later : List Word} {false_ : Ident → Bool}
    (he : let_.entry.change.isSome)
    (hp : Present as (entries (later ++ (w :: since ++ let_ :: early))))
    (hb : Since bs early.length (entries (later ++ (w :: since ++ [let_]))))
    (honest : ∀ l v s, w :: since ++ [let_] = l ++ v :: s → false_ v.signer = false →
      Honest L as (s ++ early) v)
    (half : 2 * ((asked L me found early w.admins (w :: since ++ [let_])).filter false_).length
      ≤ (asked L me found early w.admins (w :: since ++ [let_])).length)
    (h : enough L me found early (w :: since ++ [let_]) = true) :
    judged L (gathered L bs (entries (later ++ (w :: since ++ let_ :: early))))
        (entries (later ++ (w :: since ++ let_ :: early)))
      = trail L as (entries (later ++ (w :: since ++ let_ :: early))) := by
  refine judged_same L hp ?_
  have he' : (missing me (signed L me found early (w :: (since ++ [let_]))) w.admins).length
      < (signed L me found early (w :: (since ++ [let_]))).length := of_decide_eq_true h
  obtain ⟨x, hx, hf⟩ : ∃ x ∈ signed L me found early (w :: since ++ [let_]),
      false_ x = false := by
    apply Classical.byContradiction
    intro no
    have all : (signed L me found early (w :: since ++ [let_])).filter false_
        = signed L me found early (w :: since ++ [let_]) :=
      List.filter_eq_self.mpr fun x hx => by
        cases hf : false_ x with
        | true => rfl
        | false => exact absurd ⟨x, hx, hf⟩ no
    simp only [List.cons_append] at half all
    simp only [asked, List.filter_append, all, List.length_append] at half
    omega
  obtain ⟨l, v, s, eq, rfl⟩ := signed_wrote L hx
  obtain ⟨k, hk⟩ := honest l v s eq hf
  have whole : w :: since ++ let_ :: early = l ++ (v :: (s ++ early)) := by
    have : w :: since ++ let_ :: early = (w :: since ++ [let_]) ++ early := by simp
    rw [this, eq]; simp
  have hw := (Prod.mk.inj hk).1
  rw [whole] at hp ⊢
  -- the action the newcomer was let in with is the oldest of these
  have hcur : as (entries (s ++ early)).length ∈ v.entry.holders →
      current L as (v.entry :: entries (s ++ early))
        = some (write L as (entries (s ++ early)) v.entry.holders k).2 := by
    intro hm
    have := honest_current L (k := k) hm
    rwa [← hw] at this
  have present_v : as (entries (s ++ early)).length ∈ v.entry.holders := by
    have drop : ∀ {a b : List Entry}, Present as (a ++ b) → Present as b := by
      intro a
      induction a with
      | nil => intro b h; exact h
      | cons x a ih => intro b h; exact ih h.2
    have := hp
    simp only [entries, List.map_append, List.map_cons] at this
    have := drop (drop this)
    simpa [entries] using this.1
  have hcur := hcur present_v
  rcases List.eq_nil_or_concat s with rfl | ⟨s', z, rfl⟩
  · -- it is their action itself
    have hz : v = let_ := by
      have := congrArg (·.reverse.head?) eq
      simpa using this.symm
    subst hz
    have := one_honest_word L (as := as) (bs := bs) (e := v.entry) (early := entries early)
      (since := []) (later := entries (later ++ l)) he (by simpa [entries] using hcur)
      (by simpa [entries] using hp)
      (by rw [eq] at hb; simpa [entries] using hb)
    simpa [entries] using this
  · have hz : z = let_ := by
      have := congrArg (·.reverse.head?) eq
      simpa using this.symm
    subst hz
    have := one_honest_word L (as := as) (bs := bs) (e := z.entry) (early := entries early)
      (since := v.entry :: entries s') (later := entries (later ++ l)) he
      (by simpa [entries] using hcur) (by simpa [entries] using hp)
      (by rw [eq] at hb; simpa [entries] using hb)
    simpa [entries] using this

/-- The word of an honest admin counts for a newcomer who has found the keys:
    nobody has to sign anything apart. -/
theorem honest_word_counts {as : Nat → Holder} {me : Ident} {found : List Held}
    {early since : List Word} {w : Word}
    (hp : Present as (entries (w :: since ++ early)))
    (hf : ∀ x ∈ trail L as (entries (w :: since ++ early)), x ∈ found)
    (hw : Honest L as (since ++ early) w) (ha : w.signer ∈ w.admins) (hme : w.signer ≠ me) :
    w.signer ∈ signed L me found early (w :: since) := by
  obtain ⟨k, hk⟩ := hw
  obtain ⟨h1, h2⟩ := Prod.mk.inj hk
  have hj := judged_same L hp hf
  obtain ⟨i, older, ht⟩ := honest_is_read L (k := k) hp.2 hp.2 hp.1
  have ht' : trail L as (entries (w :: since ++ early)) =
      (i, (write L as (entries (since ++ early)) w.entry.holders k).2) :: older := by
    have : entries (w :: since ++ early) = w.entry :: entries (since ++ early) := rfl
    rw [this]
    conv => lhs; rw [h1]
    exact ht
  have hs : signsFor L found (since ++ early) w = true := by
    have : inForce L found (w :: (since ++ early)) = w.lock := by
      unfold inForce
      rw [show w :: (since ++ early) = w :: since ++ early from rfl, hj, ht', h2]; rfl
    simp [signsFor, this, h2, ha]
  simp only [signed, hs, Bool.true_and]
  by_cases hin : w.signer ∈ signed L me found early since
  · simp [hin]
  · simp [hin, hme]

end

/-! ## Bruno lets Nina in with a key that leaves one out -/

def dora : Holder := ⟨4, 0⟩
def all4 : List Holder := [anna, bruno, carla, dora]
def admins4 : List Ident := all4.map (·.who)

def word (signer : Holder) (holders : List Holder) (change : Option Change) (lock : Key) : Word :=
  ⟨⟨holders, change⟩, signer.who, admins4, some lock⟩

/-- Two good changes of key, before Nina. -/
def beforeNina : List Word :=
  [word anna all4 (some (.make toy (some (0, 1)) all4 2)) 2,
   word anna all4 (some (.make toy none all4 1)) 1]
def all5 : List Holder := all4 ++ [nina]
/-- Bruno goes on from the first, as if the second had not been good. -/
def wrongKey : Word := word bruno all5 (some (.make toy (some (0, 1)) all5 3)) 3
def rightKey : Word := word bruno all5 (some (.make toy (some (1, 2)) all5 3)) 3
def nothingNew (who : Holder) (k : Key) : Word := word who all5 none k

def foundBy (h : Holder) (hist : List Word) : List Held := gathered toy (fun _ => h) (entries hist)
def signedFor (since : List Word) : List Ident :=
  signed toy nina.who (foundBy nina (since ++ beforeNina)) beforeNina since
def enoughFor (since : List Word) : Bool :=
  enough toy nina.who (foundBy nina (since ++ beforeNina)) beforeNina since

-- Let in rightly: three of four admins are needed, and whatever they do counts.
#guard signedFor [rightKey] == [1] && !enoughFor [rightKey]
#guard !enoughFor [nothingNew anna 3, rightKey]
-- The same admin twice is one.
#guard !enoughFor [nothingNew anna 3, nothingNew anna 3, rightKey]
#guard enoughFor [nothingNew carla 3, nothingNew anna 3, rightKey]
-- Let in wrongly by Bruno, with Dora's help: two of four are not enough, though
-- somebody else has signed.
#guard signedFor [nothingNew dora 3, wrongKey] == [4, 1] && !enoughFor [nothingNew dora 3, wrongKey]
-- Anna finds it wrong: her next action brings a right key, and the words of Bruno
-- and Dora are of no use any more.
def annaRights : Word := word anna all5 (some (.make toy (some (1, 2)) all5 4)) 4
#guard signedFor [annaRights, nothingNew dora 3, wrongKey] == [0]
#guard judged toy (foundBy nina ([annaRights, nothingNew dora 3, wrongKey] ++ beforeNina))
    (entries ([annaRights, nothingNew dora 3, wrongKey] ++ beforeNina)) == [(4, 4), (1, 2), (0, 1)]
-- In a group with one admin, that admin is the majority.
#guard enough toy nina.who (foundBy nina ([{ rightKey with admins := [1] }] ++ beforeNina)) beforeNina
    [{ rightKey with admins := [1] }]
-- An admin who has signed and is one no more still counts; the newcomer's own word
-- does not.
#guard (missing 2 [1] [0, 2]).length == 1 && signedFor [nothingNew nina 3, rightKey] == [1]

end KelGroups.Sovereign.Locked
