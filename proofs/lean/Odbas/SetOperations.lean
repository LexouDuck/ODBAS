import Odbas.Binary
import Odbas.NearMisses
import Odbas.Sets

/-! What the proofs about ∩, ∪, ∖ and ▵, then those about ⊔ and ×, share. -/

namespace Odbas.Sets
open Binary

/-! ### On the eight sets that are enough for counterexamples -/

section
variable {a b c a' b' c' : Bool}

private theorem ext_of {x : ZFSet.{0}} (h : ∀ y, y ∈ x ↔ y ∈ of a b c) : x = of a b c := ZFSet.ext h

@[simp] theorem of_inter : of a b c ∩ of a' b' c' = of (a && a') (b && b') (c && c') :=
  ext_of fun y => by
    simp only [ZFSet.mem_inter, mem_of, Bool.and_eq_true]
    rcases eq_or_ne y ∅ with rfl | h0
    · simp [ne₁, ne₂]
    rcases eq_or_ne y {∅} with rfl | h1
    · simp [ne₁, ne₁.symm]
    · simp [h0, h1]; tauto
@[simp] theorem of_union : of a b c ∪ of a' b' c' = of (a || a') (b || b') (c || c') :=
  ext_of fun y => by simp only [ZFSet.mem_union, mem_of, Bool.or_eq_true]; tauto
@[simp] theorem of_diff : of a b c \ of a' b' c' = of (a && !a') (b && !b') (c && !c') :=
  ext_of fun y => by
    simp only [ZFSet.mem_sdiff, mem_of, Bool.and_eq_true, Bool.not_eq_true']
    rcases eq_or_ne y ∅ with rfl | h0
    · simp [ne₁, ne₂]
    rcases eq_or_ne y {∅} with rfl | h1
    · simp [ne₁, ne₁.symm]
    · simp [h0, h1]; tauto

end

/-! ### No set contains all others -/

theorem mem_self {a : ZFSet.{0}} : a ∈ ({a} : ZFSet) := ZFSet.mem_singleton.mpr rfl
/-- Nothing is neutral for ∩, as it would have all sets as elements. -/
theorem inter_not_neutral (e : ZFSet.{0}) : ¬ ∀ a, e ∩ a = a := fun h =>
  ZFSet.mem_irrefl e (ZFSet.mem_inter.mp ((h {e}).symm ▸ mem_self)).1
theorem union_not_absorbant (z : ZFSet.{0}) : ¬ ∀ a, z ∪ a = z := fun h => by
  have : z ∈ z ∪ {z} := ZFSet.mem_union.mpr (.inr mem_self)
  rw [h] at this
  exact ZFSet.mem_irrefl z this

/-! ### Operations whose results all differ, and are never {∅}

⊔ and × make sets of pairs, and one can read in the result what it was made from. So no two
expressions that are written differently have the same value, which refutes most properties. -/

structure Free (op : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) : Prop where
  inj {a b c d} : a ≠ ∅ → b ≠ ∅ → c ≠ ∅ → d ≠ ∅ → op a b = op c d → a = c ∧ b = d
  ne {a b} : a ≠ ∅ → b ≠ ∅ → op a b ≠ ∅
  atom (a b) : op a b ≠ {∅}

private theorem u : ({∅} : ZFSet.{0}) ≠ ∅ := singleton_ne_empty ∅

namespace Free
variable {op : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}} (F : Free op)
include F

private theorem uu : op {∅} {∅} ≠ ∅ := F.ne u u

theorem not_neutral_right (e) : ¬ ∀ a, op a e = a := fun h => F.atom _ _ (h {∅})
theorem not_neutral_left (e) : ¬ ∀ a, op e a = a := fun h => F.atom _ _ (h {∅})
theorem not_unital : ¬ Unital op := fun ⟨e, h, _⟩ => F.not_neutral_right e fun a => (h a).1
theorem not_leftUnital : ¬ LeftUnital op := fun ⟨e, h, _⟩ => F.not_neutral_left e h
theorem not_rightUnital : ¬ RightUnital op := fun ⟨e, h, _⟩ => F.not_neutral_right e h
theorem not_weaklyInversible : ¬ WeaklyInversible op := fun ⟨e, h, _⟩ =>
  h.elim (F.not_neutral_left e) (F.not_neutral_right e)
theorem not_regular : ¬ Regular op := fun h => have ⟨_, h⟩ := h {∅}; F.atom _ _ h
theorem not_uniquelyRegular : ¬ UniquelyRegular op := fun h => have ⟨_, h, _⟩ := h {∅}; F.atom _ _ h.1
theorem not_flexible : ¬ Flexible op := fun h =>
  F.atom _ _ (F.inj F.uu u u F.uu (h {∅} {∅})).1
theorem not_associative : ¬ Associative op := fun h => F.not_flexible fun a b => h a b a
theorem not_leftAlternative : ¬ LeftAlternative op := fun h =>
  F.atom _ _ (F.inj F.uu u u F.uu (h {∅} {∅})).1
theorem not_rightAlternative : ¬ RightAlternative op := fun h =>
  F.atom _ _ (F.inj F.uu u u F.uu (h {∅} {∅})).1
theorem not_powerAssociative : ¬ PowerAssociative op := fun h =>
  F.atom _ _ (F.inj u F.uu F.uu u (h {∅} 0 1)).1.symm
theorem not_moufang : ¬ Moufang op := fun h =>
  F.atom _ _ (F.inj u (F.ne u F.uu) (F.ne F.uu u) u (h {∅} {∅} {∅})).1.symm
theorem not_jordanIdentity : ¬ JordanIdentity op := fun h =>
  F.atom _ _ (F.inj F.uu F.uu u (F.ne u F.uu) (h {∅} {∅})).1
theorem not_commutative : ¬ Commutative op := fun h =>
  F.atom _ _ (F.inj u F.uu F.uu u (h {∅} (op {∅} {∅}))).1.symm
theorem not_idempotent : ¬ Idempotent op := fun h => F.atom _ _ (h {∅})
theorem not_conservative : ¬ Conservative op := fun h =>
  (h {∅} {∅}).elim (F.atom _ _) (F.atom _ _)
theorem not_unipotent : ¬ Unipotent op := fun h =>
  F.atom _ _ (F.inj u u F.uu F.uu (h {∅} (op {∅} {∅}))).1.symm
theorem not_leftZeropotent : ¬ LeftZeropotent op := fun h =>
  F.atom _ _ (F.inj u F.uu u u (h {∅} {∅})).2
theorem not_rightZeropotent : ¬ RightZeropotent op := fun h =>
  F.atom _ _ (F.inj F.uu u u u (h {∅} {∅})).1
theorem not_leftUnar : ¬ LeftUnar op := fun h =>
  F.atom _ _ (F.inj u F.uu u u (h {∅} (op {∅} {∅}) {∅})).2
theorem not_rightUnar : ¬ RightUnar op := fun h =>
  F.atom _ _ (F.inj F.uu u u u (h {∅} (op {∅} {∅}) {∅})).1
theorem not_leftZero : ¬ LeftZero op := fun h => F.atom _ _ (h {∅} {∅})
theorem not_rightZero : ¬ RightZero op := fun h => F.atom _ _ (h {∅} {∅})
theorem not_leftAutodistributive : ¬ LeftAutodistributive op := fun h =>
  F.atom _ _ (F.inj u F.uu F.uu F.uu (h {∅} {∅} {∅})).1.symm
theorem not_rightAutodistributive : ¬ RightAutodistributive op := fun h =>
  F.atom _ _ (F.inj F.uu u F.uu F.uu (h {∅} {∅} {∅})).2.symm
theorem not_leftSemimedial : ¬ LeftSemimedial op := fun h =>
  have e := (F.inj F.uu (F.ne F.uu u) (F.ne u F.uu) F.uu (h {∅} (op {∅} {∅}) {∅})).1
  F.atom _ _ (F.inj u u u F.uu e).2.symm
theorem not_rightSemimedial : ¬ RightSemimedial op := fun h =>
  have e := (F.inj (F.ne u F.uu) F.uu F.uu (F.ne F.uu u) (h {∅} {∅} (op {∅} {∅}))).1
  F.atom _ _ (F.inj u F.uu u u e).2
theorem not_medial : ¬ Medial op := fun h => F.not_leftSemimedial fun a b c => h a a b c
theorem not_central : ¬ Central op := fun h => F.atom _ _ (h {∅} {∅} {∅})
theorem not_leftDivisible : ¬ LeftDivisible op := fun h =>
  have ⟨_, h, _⟩ := h {∅} {∅}; F.atom _ _ h
theorem not_rightDivisible : ¬ RightDivisible op := fun h =>
  have ⟨_, h, _⟩ := h {∅} {∅}; F.atom _ _ h

end Free

theorem pair_ne_empty (a b : ZFSet.{0}) : ZFSet.pair a b ≠ ∅ := fun h =>
  ZFSet.notMem_empty {a} (h ▸ ZFSet.mem_pair.mpr (.inl rfl))
theorem nonempty {a : ZFSet.{0}} (h : a ≠ ∅) : ∃ x, x ∈ a :=
  (ZFSet.eq_empty_or_nonempty a).resolve_left h

theorem prod_free : Free ZFSet.prod := by
  have sub {a b c d : ZFSet.{0}} (ha : a ≠ ∅) (hb : b ≠ ∅) (h : ZFSet.prod a b = ZFSet.prod c d) :
      a ⊆ c ∧ b ⊆ d := by
    obtain ⟨x, hx⟩ := nonempty ha
    obtain ⟨y, hy⟩ := nonempty hb
    exact ⟨fun z hz => (ZFSet.pair_mem_prod.mp (h ▸ ZFSet.pair_mem_prod.mpr ⟨hz, hy⟩)).1,
      fun z hz => (ZFSet.pair_mem_prod.mp (h ▸ ZFSet.pair_mem_prod.mpr ⟨hx, hz⟩)).2⟩
  refine ⟨fun ha hb hc hd h => ?_, fun ha hb h => ?_, fun a b h => ?_⟩
  · have s := sub ha hb h
    have t := sub hc hd h.symm
    exact ⟨s.1.antisymm t.1, s.2.antisymm t.2⟩
  · obtain ⟨x, hx⟩ := nonempty ha
    obtain ⟨y, hy⟩ := nonempty hb
    exact ZFSet.notMem_empty _ (h ▸ ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩)
  · obtain ⟨x, _, y, _, e⟩ := ZFSet.mem_prod.mp (h.symm ▸ mem_self : ∅ ∈ ZFSet.prod a b)
    exact pair_ne_empty _ _ e.symm

theorem prod_leftCancellative : Binary.Except.LeftCancellative (ZFSet.prod : ZFSet.{0} → _) ∅ := by
  have sub {a b c : ZFSet.{0}} (ha : a ≠ ∅) (h : ZFSet.prod a b = ZFSet.prod a c) : b ⊆ c := by
    obtain ⟨x, hx⟩ := nonempty ha
    exact fun z hz => (ZFSet.pair_mem_prod.mp (h ▸ ZFSet.pair_mem_prod.mpr ⟨hx, hz⟩)).2
  exact fun a b c h _ _ e => (sub h e).antisymm (sub h e.symm)
theorem prod_rightCancellative : Binary.Except.RightCancellative (ZFSet.prod : ZFSet.{0} → _) ∅ := by
  have sub {a b c : ZFSet.{0}} (ha : a ≠ ∅) (h : ZFSet.prod b a = ZFSet.prod c a) : b ⊆ c := by
    obtain ⟨x, hx⟩ := nonempty ha
    exact fun z hz => (ZFSet.pair_mem_prod.mp (h ▸ ZFSet.pair_mem_prod.mpr ⟨hz, hx⟩)).1
  exact fun a b c h _ _ e => (sub h e).antisymm (sub h e.symm)


/-- ⊔: the elements of a are marked with ∅, and those of b with {∅}. -/
abbrev disjointUnion (a b : ZFSet.{0}) : ZFSet.{0} := ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b

theorem mem_left {a b x : ZFSet.{0}} : ZFSet.pair ∅ x ∈ disjointUnion a b ↔ x ∈ a := by
  simp [disjointUnion, ne₁]
theorem mem_right {a b x : ZFSet.{0}} : ZFSet.pair {∅} x ∈ disjointUnion a b ↔ x ∈ b := by
  simp [disjointUnion, ne₁.symm]
theorem disjointUnion_inj {a b c d : ZFSet.{0}} (h : disjointUnion a b = disjointUnion c d) :
    a = c ∧ b = d :=
  ⟨ZFSet.ext fun x => by rw [← mem_left (b := b), h, mem_left],
    ZFSet.ext fun x => by rw [← mem_right (a := a), h, mem_right]⟩
theorem disjointUnion_free : Free disjointUnion := by
  refine ⟨fun _ _ _ _ h => disjointUnion_inj h, fun ha _ h => ?_, fun a b h => ?_⟩
  · obtain ⟨x, hx⟩ := nonempty ha
    exact ZFSet.notMem_empty _ (h ▸ mem_left.mpr hx)
  · have : ∅ ∈ disjointUnion a b := h.symm ▸ mem_self
    rcases ZFSet.mem_union.mp this with k | k <;> obtain ⟨x, _, y, _, e⟩ := ZFSet.mem_prod.mp k <;>
      exact pair_ne_empty _ _ e.symm

end Odbas.Sets
