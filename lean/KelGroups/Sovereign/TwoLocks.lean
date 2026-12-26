/-
  KelGroups.Sovereign.TwoLocks — the copy of a group's key behind two locks,
  X25519 and ML-KEM-768: who opens what when one of them is broken.

  `Locked` takes it that a copy opens only with its holder's key. Here that is
  shown of the recipe itself, for one lock that fails: what is written in a
  history is made of named values, and `Knows` is all that can be worked out
  from some of them.

  What is assumed of the cryptography is the rules of `Knows`: a hash is not
  run backwards, a box opens with its key only, two public keys alone do not
  give what they agree on, what is sealed for a key is recovered with its
  secret only. A lock that is broken gives the secret behind any of its public
  keys, and nothing else. What is assumed of a history is what `Gone` asks of
  it, which `gone` gets from the changes of key of `Locked`: who is gone is left
  out of every later one, each of those is made by the recipe, no two members
  have one secret, and what must stay secret was written under new keys only.
-/
import KelGroups.Sovereign.Locked

namespace KelGroups.Sovereign.TwoLocks

/-- The two locks of a copy. -/
inductive Lock where
  /-- X25519, which a large quantum computer opens. -/
  | curve
  /-- ML-KEM-768. -/
  | lattice
  deriving DecidableEq, Repr

/-- What a derived value is for: no two uses share one. -/
inductive Label where
  | secret (l : Lock)
  | once
  | coins
  | box
  | before
  | content
  | print
  deriving DecidableEq, Repr

inductive Term where
  /-- The secret a member signs with: all that they keep. -/
  | own (n : Nat)
  /-- A key of the group, 32 random bytes. -/
  | gkey (n : Nat)
  /-- Something a member writes. -/
  | words (n : Nat)
  /-- What everybody knows: a place in a history, a label, a name. -/
  | name (n : Nat)
  /-- The copy that opens nothing. -/
  | blank
  | pair (a b : Term)
  | hash (l : Label) (of : Term)
  | pub (l : Lock) (secret : Term)
  /-- What two X25519 keys agree on, by their two secrets. -/
  | agreed (once own : Term)
  /-- What travels to the owner of an ML-KEM key, and the secret it carries. -/
  | wrapped (to coins : Term)
  | shared (to coins : Term)
  | box (key inside : Term)
  deriving DecidableEq, Repr

/-- Everything that can be worked out from what is `given`, where these locks
    are `broken`. -/
inductive Knows (broken : Lock → Prop) (given : Term → Prop) : Term → Prop
  | given {t} : given t → Knows broken given t
  | name (n) : Knows broken given (.name n)
  | blank : Knows broken given .blank
  | pair {a b} : Knows broken given a → Knows broken given b → Knows broken given (.pair a b)
  | fst {a b} : Knows broken given (.pair a b) → Knows broken given a
  | snd {a b} : Knows broken given (.pair a b) → Knows broken given b
  | hash {a} (l) : Knows broken given a → Knows broken given (.hash l a)
  | pub {s} (l) : Knows broken given s → Knows broken given (.pub l s)
  | agreeOnce {a b} : Knows broken given a → Knows broken given (.pub .curve b) →
      Knows broken given (.agreed a b)
  | agreeOwn {a b} : Knows broken given b → Knows broken given (.pub .curve a) →
      Knows broken given (.agreed a b)
  | wrap {p c} : Knows broken given p → Knows broken given c → Knows broken given (.wrapped p c)
  | share {p c} : Knows broken given p → Knows broken given c → Knows broken given (.shared p c)
  | unwrap {s c} : Knows broken given s → Knows broken given (.wrapped (.pub .lattice s) c) →
      Knows broken given (.shared (.pub .lattice s) c)
  /- ML-KEM opened gives back what was sealed with, too. -/
  | recover {s c} : Knows broken given s → Knows broken given (.wrapped (.pub .lattice s) c) →
      Knows broken given c
  | box {k m} : Knows broken given k → Knows broken given m → Knows broken given (.box k m)
  | unbox {k m} : Knows broken given (.box k m) → Knows broken given k → Knows broken given m
  | broken {l s} : broken l → Knows broken given (.pub l s) → Knows broken given s

/-! ## The recipe -/

/-- The secret of each lock is made from the member's own secret, each under
    its own label: neither is made from the other. -/
def secretOf (l : Lock) (n : Nat) : Term := .hash (.secret l) (.own n)

/-- What is written, signed, in the event that makes the identity, and again in
    every event that replaces its key. -/
def publicOf (l : Lock) (n : Nat) : Term := .pub l (secretOf l n)

/-- The X25519 secret made for all the copies of a key in a place. -/
def once (p k : Nat) : Term := .hash .once (.pair (.gkey k) (.name p))

/-- The randomness ML-KEM is given: from the group's key, the place and the
    key it is sealed for. -/
def coins (p k : Nat) (to : Term) : Term := .hash .coins (.pair (.gkey k) (.pair (.name p) to))

/-- The key of a copy's box: from what both locks give, from everything that
    is public in the copy, and from where (`p`: the group and the head) and for
    whom (`who`: the member's identifier) it is made. -/
def boxKey (p who : Nat) (byCurve byLattice once sent curve lattice : Term) : Term :=
  .hash .box (.pair byCurve (.pair byLattice (.pair once (.pair sent
    (.pair curve (.pair lattice (.pair (.name p) (.name who))))))))

/-- A copy's box has another key for any other place or member. -/
theorem boxKey_bound {p p' who who' : Nat} {a b c d e f a' b' c' d' e' f' : Term}
    (h : boxKey p who a b c d e f = boxKey p' who' a' b' c' d' e' f') : p = p' ∧ who = who' := by
  simp only [boxKey, Term.hash.injEq, Term.pair.injEq, Term.name.injEq, true_and] at h
  exact h.2.2.2.2.2.2

/-- The copy of key `k` in place `p` for the member `who`, whose own secret is
    `n`. -/
def copy (p who k n : Nat) : Term :=
  let o := once p k
  let c := coins p k (publicOf .lattice n)
  let t := Term.wrapped (publicOf .lattice n) c
  let key := boxKey p who (.agreed o (secretOf .curve n)) (.shared (publicOf .lattice n) c)
    (.pub .curve o) t (publicOf .curve n) (publicOf .lattice n)
  .pair (.pub .curve o) (.pair t (.box key (.gkey k)))

/-- The copy made for a member: for who has a public key nothing can be locked
    with, the empty one. Never one lock alone. -/
def copyFor (usable : Nat → Bool) (p who k n : Nat) : Term :=
  if usable n then copy p who k n else .blank

/-- What a history shows to whoever has it: the server, a backup that got out. -/
inductive Written where
  | member (n : Nat)
  | copy (p who k n : Nat)
  | blank
  /-- The key before, locked with the new one. -/
  | before (p new old : Nat)
  | content (p k w : Nat)
  | print (p k : Nat)
  deriving DecidableEq, Repr

def Written.term : Written → Term
  | .member n => .pair (publicOf .curve n) (publicOf .lattice n)
  | .copy p who k n => TwoLocks.copy p who k n
  | .blank => .blank
  | .before p new old => .box (.hash .before (.pair (.gkey new) (.name p))) (.gkey old)
  | .content p k w => .box (.hash .content (.pair (.gkey k) (.name p))) (.words w)
  | .print p k => .hash .print (.pair (.gkey k) (.name p))

/-! ## Who is gone, and what is new to them -/

/-- A history, somebody who has all of it and everything of those who are gone,
    and the keys made after the last of them left. -/
structure Gone where
  history : List Written
  /-- Whose own secret they have: a former member, a thief of a key. -/
  own : Nat → Prop
  /-- The keys made since. -/
  new : Nat → Prop
  /-- What was written under those, and under no older key. -/
  secret : Nat → Prop
  no_copy : ∀ p who k n, Written.copy p who k n ∈ history → new k → ¬ own n
  no_way_back : ∀ p j k, Written.before p j k ∈ history → new k → new j
  only_new : ∀ p k w, Written.content p k w ∈ history → secret w → new k

/-- What they start from: the history, those secrets, and every older key. -/
def Gone.has (g : Gone) (t : Term) : Prop :=
  (∃ w ∈ g.history, t = w.term) ∨ (∃ n, g.own n ∧ t = .own n) ∨ (∃ k, ¬ g.new k ∧ t = .gkey k)

/-! ## One lock is enough -/

/-- What may be known without giving anything away: a predicate that holds of
    all that is given, and that no rule of `Knows` leads out of. -/
def Harmless (broken : Lock → Prop) (g : Gone) : Term → Prop
  | .own n => g.own n
  | .gkey k => ¬ g.new k
  | .words w => ¬ g.secret w
  | .name _ => True
  | .blank => True
  | .pair a b => Harmless broken g a ∧ Harmless broken g b
  | .hash (.secret l) a => Harmless broken g a ∨ broken l
  | .hash .once a => Harmless broken g a ∨ broken .curve
  | .hash .coins a => Harmless broken g a ∨ broken .lattice
  | .hash .box a => Harmless broken g a
  | .hash .before a => Harmless broken g a
  | .hash .content a => Harmless broken g a
  | .hash .print _ => True
  | .pub l s => broken l → Harmless broken g s
  | .agreed a b => Harmless broken g a ∨ Harmless broken g b
  | .wrapped (.pub .lattice s) c => Harmless broken g s → Harmless broken g c
  | .wrapped _ _ => True
  | .shared (.pub .lattice s) c => Harmless broken g c ∨ Harmless broken g s
  | .shared _ c => Harmless broken g c
  | .box k m => Harmless broken g k → Harmless broken g m

section
variable {broken : Lock → Prop} {g : Gone}

theorem harmless_wrapped {to c : Term} (h : Harmless broken g c) :
    Harmless broken g (.wrapped to c) := by
  cases to with
  | pub l s => cases l <;> simp only [Harmless] <;> first | trivial | exact fun _ => h
  | _ => simp only [Harmless]

theorem harmless_shared {to c : Term} (h : Harmless broken g c) :
    Harmless broken g (.shared to c) := by
  cases to with
  | pub l s => cases l <;> simp only [Harmless] <;> first | exact h | exact .inl h
  | _ => simp only [Harmless]; exact h

theorem published_harmless (one : ¬ (broken .curve ∧ broken .lattice))
    {w : Written} (hw : w ∈ g.history) : Harmless broken g w.term := by
  cases w with
  | member n =>
    simp only [Written.term, publicOf, secretOf, Harmless]
    exact ⟨fun h => .inr h, fun h => .inr h⟩
  | blank => simp only [Written.term, Harmless]
  | print p k => simp only [Written.term, Harmless]
  | before p j k =>
    simp only [Written.term, Harmless]
    exact fun h hk => h.1 (g.no_way_back p j k hw hk)
  | content p k w =>
    simp only [Written.term, Harmless]
    exact fun h hw' => h.1 (g.only_new p k w hw hw')
  | copy p who k n =>
    have hc := g.no_copy p who k n hw
    simp only [Written.term, TwoLocks.copy, boxKey, publicOf, secretOf, once, coins, Harmless]
    refine ⟨fun h => .inr h, ?_, ?_⟩
    · rintro (h | h)
      · exact .inl ⟨fun hk => hc hk h, trivial, fun _ => .inl h⟩
      · exact .inr h
    · intro hkey hk
      have hn : ¬ g.own n := hc hk
      obtain ⟨hx, hm, _⟩ := hkey
      apply one
      constructor
      · rcases hx with (h | h) | (h | h)
        · exact absurd hk h.1
        · exact h
        · exact absurd h hn
        · exact h
      · rcases hm with (h | h) | (h | h)
        · exact absurd hk h.1
        · exact h
        · exact absurd h hn
        · exact h

theorem knows_harmless (one : ¬ (broken .curve ∧ broken .lattice))
    {t : Term} (h : Knows broken g.has t) : Harmless broken g t := by
  induction h with
  | given hg =>
    rcases hg with ⟨w, hw, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨k, hk, rfl⟩
    · exact published_harmless one hw
    · simpa only [Harmless] using hn
    · simpa only [Harmless] using hk
  | name => simp only [Harmless]
  | blank => simp only [Harmless]
  | pair _ _ a b => simp only [Harmless]; exact ⟨a, b⟩
  | fst _ h => simp only [Harmless] at h; exact h.1
  | snd _ h => simp only [Harmless] at h; exact h.2
  | hash l _ h =>
    cases l with
    | print => simp only [Harmless]
    | _ => simp only [Harmless]; first | exact h | exact .inl h
  | pub l _ h => simp only [Harmless]; exact fun _ => h
  | agreeOnce _ _ a _ => simp only [Harmless]; exact .inl a
  | agreeOwn _ _ b _ => simp only [Harmless]; exact .inr b
  | wrap _ _ _ c => exact harmless_wrapped c
  | share _ _ _ c => exact harmless_shared c
  | unwrap _ _ s _ => simp only [Harmless]; exact .inr s
  | recover _ _ s t => simp only [Harmless] at t; exact t s
  | box _ _ _ m => simp only [Harmless]; exact fun _ => m
  | unbox _ _ b k => simp only [Harmless] at b; exact b k
  | broken hl _ h => simp only [Harmless] at h; exact h hl

end

/-- With either lock broken, or none, whoever has the whole history and all
    that the gone ever had learns no key made after they left, and nothing
    written under one. -/
theorem one_lock_is_enough {broken : Lock → Prop} (g : Gone)
    (one : ¬ (broken .curve ∧ broken .lattice)) :
    (∀ k, g.new k → ¬ Knows broken g.has (.gkey k)) ∧
    (∀ w, g.secret w → ¬ Knows broken g.has (.words w)) :=
  ⟨fun _ hk h => knows_harmless one h hk, fun _ hw h => knows_harmless one h hw⟩

/-! ## The histories this program writes

  `one_lock_is_enough` asks of a history that no copy of a new key is for
  somebody gone, and no way back leads to one. That is what `Locked` gets from
  its changes of key: here it is carried over. -/

section
open Locked

/-- Every copy and every locked earlier key in `written` comes from a change of
    key of this history, a holder's `own` being the secret they sign with. -/
structure Shows (L : Locks) (hist : List Entry) (written : List Written) : Prop where
  copy : ∀ p who k n, Written.copy p who k n ∈ written →
    ∃ e ∈ hist, ∃ c, e.change = some c ∧ ∃ h : Holder, h.own = n ∧ (h, L.copy k h) ∈ c.copies
  before : ∀ p j k, Written.before p j k ∈ written →
    ∃ e ∈ hist, ∃ c, e.change = some c ∧ ∃ i, c.back = some (i, L.link j k)

/-- Where `these` are gone in `Locked`'s sense, what the history shows is a
    `Gone`: the two things it asks of the copies are not assumed, they follow.
    What is asked besides: that no two members have one secret, and that what
    must stay secret was written under new keys only. -/
def gone (L : Locks) (tight : Tight L) {these : Holder → Prop} {new : Key → Prop}
    {after before : List Entry}
    (ha : ∀ e ∈ after, NotFor L these new e) (hb : ∀ e ∈ before, Without L new e)
    (apart : ∀ h h' : Holder, these h → h'.own = h.own → these h')
    (written : List Written) (shows : Shows L (after ++ before) written)
    (secret : Nat → Prop)
    (only_new : ∀ p k w, Written.content p k w ∈ written → secret w → new k) : Gone where
  history := written
  own n := ∃ h, these h ∧ h.own = n
  new := new
  secret := secret
  no_copy p who k n hw hk := by
    rintro ⟨g, hg, hgn⟩
    obtain ⟨e, he, c, hc, h, hn, hcopy⟩ := shows.copy p who k n hw
    rcases List.mem_append.mp he with he | he
    · obtain ⟨absent, made⟩ := ha e he
      obtain ⟨_, k', _, rfl⟩ := made c hc
      obtain ⟨x, hx, heq⟩ := List.mem_map.mp hcopy
      have same : x = h := (Prod.mk.inj heq).1
      exact absent h (same ▸ hx) (apart g h hg (hn.trans hgn.symm))
    · exact (hb e he c hc).1 _ _ _ hcopy (L.open_copy k h) hk
  no_way_back p j k hw hk := by
    obtain ⟨e, he, c, hc, i, hback⟩ := shows.before p j k hw
    rcases List.mem_append.mp he with he | he
    · obtain ⟨_, made⟩ := ha e he
      obtain ⟨bf, k', hk', rfl⟩ := made c hc
      cases bf with
      | none => cases hback
      | some b =>
        simp only [Change.make, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hback
        have follows := L.follow_link j k
        rw [← hback.2] at follows
        exact (tight.follow_own follows).1 ▸ hk'
    · exact absurd hk ((hb e he c hc).2 _ _ _ _ hback (L.follow_link j k))
  only_new := only_new

end

/-! ## What every holder and reader does -/

section
variable {broken : Lock → Prop} {given : Term → Prop} {p who k n : Nat}

/-- The member opens their copy with the secret they sign with, and nothing
    more. -/
theorem holder_opens (hc : given (copy p who k n)) (ho : given (.own n)) :
    Knows broken given (.gkey k) := by
  have own := Knows.given (broken := broken) ho
  have x : Knows broken given (secretOf .curve n) := own.hash _
  have m : Knows broken given (secretOf .lattice n) := own.hash _
  have c := Knows.given (broken := broken) hc
  have o := c.fst
  have t := c.snd.fst
  have b := c.snd.snd
  have pm : Knows broken given (publicOf .lattice n) := m.pub _
  have px : Knows broken given (publicOf .curve n) := x.pub _
  have key := Knows.hash .box ((x.agreeOwn o).pair ((m.unwrap t).pair
    (o.pair (t.pair (px.pair (pm.pair ((Knows.name p).pair (Knows.name who))))))))
  exact b.unbox key

/-- Whoever has the group's key and the members' public keys makes every copy
    again, and so sees whether each is right. -/
theorem reader_makes_it_again (usable : Nat → Bool) (hk : Knows broken given (.gkey k))
    (hm : Knows broken given (Written.member n).term) :
    Knows broken given (copyFor usable p who k n) := by
  unfold copyFor
  split
  · have px := hm.fst
    have pm := hm.snd
    have o : Knows broken given (once p k) := (hk.pair (.name p)).hash _
    have c : Knows broken given (coins p k (publicOf .lattice n)) :=
      (hk.pair ((Knows.name p).pair pm)).hash _
    have po : Knows broken given (.pub .curve (once p k)) := o.pub _
    have t := pm.wrap c
    have key := Knows.hash .box ((o.agreeOnce px).pair ((pm.share c).pair
      (po.pair (t.pair (px.pair (pm.pair ((Knows.name p).pair (Knows.name who))))))))
    exact po.pair (t.pair (key.box hk))
  · exact .blank

/-- With both locks broken, the history alone gives the key: that is all that
    breaking one of them has to be joined by. -/
theorem both_broken_opens (both : broken .curve ∧ broken .lattice)
    (hc : given (copy p who k n)) (hm : given (Written.member n).term) :
    Knows broken given (.gkey k) := by
  have c := Knows.given (broken := broken) hc
  have mem := Knows.given (broken := broken) hm
  have px := mem.fst
  have pm := mem.snd
  have o := c.fst
  have t := c.snd.fst
  have b := c.snd.snd
  have once' := Knows.broken both.1 o
  have m := Knows.broken both.2 pm
  have key := Knows.hash .box ((once'.agreeOnce px).pair ((m.unwrap t).pair
    (o.pair (t.pair (px.pair (pm.pair ((Knows.name p).pair (Knows.name who))))))))
  exact b.unbox key

end

/-! ## Four recipes that would fall with one lock -/

/-- X25519 is broken, ML-KEM is not. -/
def curveBroken : Lock → Prop := fun l => l = .curve

theorem curveBroken_curve : curveBroken .curve := rfl

/-- Behind X25519 alone, as today, and as a fallback for a member whose ML-KEM
    key is not usable would be. -/
def curveAlone (p k n : Nat) : Term :=
  .pair (.pub .curve (once p k))
    (.box (.hash .box (.agreed (once p k) (secretOf .curve n))) (.gkey k))

theorem curveAlone_falls {given : Term → Prop} {p k n : Nat}
    (hc : given (curveAlone p k n)) (hm : given (Written.member n).term) :
    Knows curveBroken given (.gkey k) := by
  have c := Knows.given (broken := curveBroken) hc
  have mem := Knows.given (broken := curveBroken) hm
  have once' := Knows.broken curveBroken_curve c.fst
  exact c.snd.unbox ((once'.agreeOnce mem.fst).hash .box)

/-- The box key from the two shared secrets, as in `copy`, without what is
    public in it. -/
def boxOf (x m k : Term) : Term := .box (.hash .box (.pair x m)) k

/-- The ML-KEM secret made from the X25519 one. -/
def chained (p k n : Nat) : Term :=
  let m := Term.hash (.secret .lattice) (secretOf .curve n)
  let c := coins p k (.pub .lattice m)
  .pair (.pub .curve (once p k)) (.pair (.wrapped (.pub .lattice m) c)
    (boxOf (.agreed (once p k) (secretOf .curve n)) (.shared (.pub .lattice m) c) (.gkey k)))

theorem chained_falls {given : Term → Prop} {p k n : Nat}
    (hc : given (chained p k n)) (hm : given (publicOf .curve n)) :
    Knows curveBroken given (.gkey k) := by
  have c := Knows.given (broken := curveBroken) hc
  have px := Knows.given (broken := curveBroken) hm
  have x := Knows.broken curveBroken_curve px
  have m := x.hash (.secret .lattice)
  have o := Knows.broken curveBroken_curve c.fst
  exact c.snd.snd.unbox (((o.agreeOnce px).pair (m.unwrap c.snd.fst)).hash .box)

/-- ML-KEM sealed with randomness that anybody has: its secret is anybody's. -/
def openCoins (p k n : Nat) : Term :=
  let c := Term.name p
  .pair (.pub .curve (once p k)) (.pair (.wrapped (publicOf .lattice n) c)
    (boxOf (.agreed (once p k) (secretOf .curve n)) (.shared (publicOf .lattice n) c) (.gkey k)))

theorem openCoins_falls {given : Term → Prop} {p k n : Nat}
    (hc : given (openCoins p k n)) (hm : given (Written.member n).term) :
    Knows curveBroken given (.gkey k) := by
  have c := Knows.given (broken := curveBroken) hc
  have mem := Knows.given (broken := curveBroken) hm
  have o := Knows.broken curveBroken_curve c.fst
  exact c.snd.snd.unbox (((o.agreeOnce mem.fst).pair (mem.snd.share (.name p))).hash .box)

/-- One secret used for both the X25519 key and the randomness of ML-KEM:
    breaking X25519 gives the one, and with it the other. -/
def oneSecret (p k n : Nat) : Term :=
  let c := once p k
  .pair (.pub .curve (once p k)) (.pair (.wrapped (publicOf .lattice n) c)
    (boxOf (.agreed (once p k) (secretOf .curve n)) (.shared (publicOf .lattice n) c) (.gkey k)))

theorem oneSecret_falls {given : Term → Prop} {p k n : Nat}
    (hc : given (oneSecret p k n)) (hm : given (Written.member n).term) :
    Knows curveBroken given (.gkey k) := by
  have c := Knows.given (broken := curveBroken) hc
  have mem := Knows.given (broken := curveBroken) hm
  have o := Knows.broken curveBroken_curve c.fst
  exact c.snd.snd.unbox (((o.agreeOnce mem.fst).pair (mem.snd.share o)).hash .box)

/-! ## A witness -/

/-- Anna is member 1, Bruno member 2. A key, 10, for both; Bruno leaves; a new
    key, 11, for Anna alone, and something written under it. -/
def left : Gone where
  history :=
    [.member 1, .member 2, .print 0 10, .copy 0 1 10 1, .copy 0 2 10 2,
     .before 1 11 10, .copy 1 1 11 1, .content 1 11 7]
  own n := n = 2
  new k := k = 11
  secret w := w = 7
  no_copy p who k n h hk := by
    simp only [List.mem_cons, Written.copy.injEq, List.not_mem_nil, or_false,
      reduceCtorEq, false_or] at h
    omega
  no_way_back p j k h hk := by
    simp only [List.mem_cons, Written.before.injEq, List.not_mem_nil, or_false,
      reduceCtorEq, false_or] at h
    omega
  only_new p k w h hw := by
    simp only [List.mem_cons, Written.content.injEq, List.not_mem_nil, or_false,
      reduceCtorEq, false_or] at h
    omega

theorem left_shows (w : Written) (h : w ∈ left.history) : left.has w.term :=
  .inl ⟨w, h, rfl⟩

/-- With X25519 broken Bruno gets Anna's X25519 secret, and still not the new
    key nor what is written under it. -/
example :
    Knows curveBroken left.has (secretOf .curve 1) ∧
    ¬ Knows curveBroken left.has (.gkey 11) ∧ ¬ Knows curveBroken left.has (.words 7) := by
  have one : ¬ (curveBroken .curve ∧ curveBroken .lattice) := fun h => nomatch h.2
  refine ⟨?_, (one_lock_is_enough left one).1 11 rfl, (one_lock_is_enough left one).2 7 rfl⟩
  have anna : Knows curveBroken left.has (Written.member 1).term :=
    .given (left_shows _ (by simp [left]))
  exact Knows.broken curveBroken_curve anna.fst

/-- With both locks broken he has them. -/
example : Knows (fun _ => True) left.has (.gkey 11) :=
  both_broken_opens (p := 1) (who := 1) (n := 1) ⟨trivial, trivial⟩
    (left_shows (.copy 1 1 11 1) (by simp [left])) (left_shows (.member 1) (by simp [left]))

/-- And Anna, with her own secret and nothing else kept, has both keys. -/
example (broken : Lock → Prop) :
    Knows broken (fun t => left.has t ∨ t = .own 1) (.gkey 11) :=
  holder_opens (p := 1) (who := 1) (n := 1)
    (.inl (left_shows (.copy 1 1 11 1) (by simp [left]))) (.inr rfl)

/-! ## A witness from the changes of key -/

def annaHolds : Locked.Holder := ⟨1, 1⟩
def brunoHolds : Locked.Holder := ⟨2, 2⟩

/-- Anna and Bruno with a key, 1. -/
def together : List Locked.Entry :=
  [⟨[annaHolds, brunoHolds], some (.make Locked.toy none [annaHolds, brunoHolds] 1)⟩]

/-- Bruno leaves: a new key, 2, for Anna alone. -/
def without : List Locked.Entry :=
  [⟨[annaHolds], some (.make Locked.toy (some (0, 1)) [annaHolds] 2)⟩]

/-- `gone` applies to what this history shows. -/
def brunoLeft : Gone := by
  refine gone Locked.toy Locked.toy_tight (these := fun h => h.own = 2) (new := (· = 2))
    (after := without) (before := together) ?_ ?_ (fun _ _ h e => e.trans h)
    [.copy 0 1 1 1, .copy 0 2 1 2, .copy 1 1 2 1, .before 1 2 1, .content 1 2 7] ?_ (· = 7) ?_
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    refine ⟨fun h hm => ?_, fun c hc => ⟨some (0, 1), 2, rfl, (Option.some.inj hc).symm⟩⟩
    obtain rfl := List.mem_singleton.mp hm
    decide
  · intro e he c hc
    obtain rfl := List.mem_singleton.mp he
    obtain rfl := Option.some.inj hc
    refine ⟨fun h b k hm ho hk => ?_, fun _ _ _ _ hb => nomatch hb⟩
    obtain ⟨x, _, heq⟩ := List.mem_map.mp hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [Locked.toy.open_copy] at ho
    obtain rfl := Option.some.inj ho
    exact absurd (show (1 : Nat) = 2 from hk) (by decide)
  · constructor
    · intro p who k n h
      simp only [List.mem_cons, Written.copy.injEq, List.not_mem_nil, or_false,
        reduceCtorEq] at h
      rcases h with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), _, rfl, annaHolds, rfl,
          List.mem_cons_self ..⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), _, rfl, brunoHolds, rfl,
          List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
      · exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), _, rfl, annaHolds, rfl,
          List.mem_cons_self ..⟩
    · intro p j k h
      simp only [List.mem_cons, Written.before.injEq, List.not_mem_nil, or_false,
        reduceCtorEq, false_or] at h
      obtain ⟨_, rfl, rfl⟩ := h
      exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), _, rfl, 0, rfl⟩
  · intro p k w h _
    simp only [List.mem_cons, Written.content.injEq, List.not_mem_nil, or_false,
      reduceCtorEq, false_or] at h
    exact h.2.1

/-- With X25519 broken Bruno has the key he had, and not the new one. -/
example : Knows curveBroken brunoLeft.has (.gkey 1) ∧ ¬ Knows curveBroken brunoLeft.has (.gkey 2) := by
  have one : ¬ (curveBroken .curve ∧ curveBroken .lattice) := fun h => nomatch h.2
  exact ⟨.given (.inr (.inr ⟨1, by show ¬ (1 = 2); decide, rfl⟩)),
    (one_lock_is_enough brunoLeft one).1 2 rfl⟩

end KelGroups.Sovereign.TwoLocks
