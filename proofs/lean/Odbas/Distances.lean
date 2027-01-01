import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Binary

/-! Proofs for the distance between two numbers, |a − b|. It has a neutral element, 0, but only among the
numbers from 0 up: |0 − a| is not a when a is negative. So there are two parts. -/

namespace Odbas.Distances
set_option linter.unusedSectionVars false
open Binary

/-! ### Numbers from 0 up -/

/-- `v` is the number itself, seen in an ordered field. -/
structure Distance {S K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (f : S → S → S)
    (v : S → K) (zero : S) : Prop where
  injective : ∀ {a b}, v a = v b → a = b
  same : ∀ a b, v (f a b) = |v a - v b|
  positive : ∀ a, 0 ≤ v a
  zero : v zero = 0

namespace Distance
variable {S K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {f : S → S → S} {v : S → K}
  {zero : S} (d : Distance f v zero)
include d

theorem closed : Closed f := fun _ _ => ⟨_, rfl⟩
theorem wellDefined : WellDefined f := by rintro a b c d rfl rfl; rfl
theorem commutative : Commutative f := fun a b => d.injective (by rw [d.same, d.same, abs_sub_comm])
theorem flexible : Flexible f := fun a b => by rw [d.commutative, d.commutative a b]
theorem self (a : S) : f a a = zero := d.injective (by rw [d.same, d.zero, sub_self, abs_zero])
theorem neutral : Neutral f zero := fun a => by
  have : f a zero = a := d.injective (by rw [d.same, d.zero, sub_zero, abs_of_nonneg (d.positive a)])
  exact ⟨this, (d.commutative _ _).trans this⟩
theorem only {e : S} (h : Neutral f e) : e = zero := (d.neutral e).2.symm.trans (h zero).1
theorem unital : Unital f := ⟨zero, d.neutral, fun _ => d.only⟩
theorem leftUnital : LeftUnital f :=
  ⟨zero, fun a => (d.neutral a).2, fun e h => (d.neutral e).1.symm.trans (h zero)⟩
theorem rightUnital : RightUnital f :=
  ⟨zero, fun a => (d.neutral a).1, fun e h => (d.neutral e).2.symm.trans (h zero)⟩
theorem inversible : Inversible f := ⟨zero, d.neutral, fun a => ⟨a, d.self a, d.self a⟩⟩
theorem leftInversible : LeftInversible f := ⟨zero, d.neutral, fun a => ⟨a, d.self a⟩⟩
theorem rightInversible : RightInversible f := ⟨zero, d.neutral, fun a => ⟨a, d.self a⟩⟩
theorem weaklyInversible : WeaklyInversible f :=
  ⟨zero, .inr fun a => (d.neutral a).1, fun a => ⟨a, d.self a, d.self a⟩⟩
theorem unipotent : Unipotent f := fun a b => (d.self a).trans (d.self b).symm
theorem anticommutative : Anticommutative f :=
  ⟨zero, d.neutral, fun a b => by rw [d.commutative a b, d.self]⟩
theorem leftAnticommutative : LeftAnticommutative f :=
  ⟨zero, d.neutral, fun b => ⟨b, ⟨d.self b, d.self b⟩, fun a => d.commutative a b⟩⟩
theorem rightAnticommutative : RightAnticommutative f :=
  ⟨zero, d.neutral, fun a => ⟨a, ⟨d.self a, d.self a⟩, fun b => d.commutative a b⟩⟩
theorem periodic : Periodic f := ⟨zero, d.neutral, fun a => ⟨1, d.self a⟩⟩
theorem jordanIdentity : JordanIdentity f := fun a b => by
  rw [d.self, (d.neutral _).1, (d.neutral b).1]
/-- aⁿ is 0 or a, in turn. -/
theorem powers (a : S) (n : Nat) : power f a (2 * n) = a ∧ power f a (2 * n + 1) = zero := by
  have next : ∀ n, power f a (n + 1) = f (power f a n) a := fun _ => rfl
  induction n with
  | zero => exact ⟨rfl, d.self a⟩
  | succ n ih =>
    have h : power f a (2 * (n + 1)) = a := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 from rfl, next, ih.2, (d.neutral a).2]
    exact ⟨h, by rw [next, h, d.self]⟩
theorem powerAssociative : PowerAssociative f := fun a m n => by
  obtain ⟨i, rfl | rfl⟩ := m.even_or_odd' <;> obtain ⟨j, rfl | rfl⟩ := n.even_or_odd'
  · rw [(d.powers a i).1, (d.powers a j).1, d.self, ← mul_add, (d.powers a _).2]
  · rw [(d.powers a i).1, (d.powers a j).2, (d.neutral a).1,
      show 2 * i + (2 * j + 1) + 1 = 2 * (i + j + 1) by omega, (d.powers a _).1]
  · rw [(d.powers a i).2, (d.powers a j).1, (d.neutral a).2,
      show 2 * i + 1 + 2 * j + 1 = 2 * (i + j + 1) by omega, (d.powers a _).1]
  · rw [(d.powers a i).2, (d.powers a j).2, d.self,
      show 2 * i + 1 + (2 * j + 1) + 1 = 2 * (i + j + 1) + 1 by omega, (d.powers a _).2]
theorem regular : Regular f := fun a => ⟨a, by rw [d.self, (d.neutral a).2]⟩
/-- 3a gives a back too: ||a − 3a| − a| = a. But a does not give 3a back. -/
theorem uniquelyRegular : UniquelyRegular f := fun a =>
  ⟨a, by simp only [d.self, (d.neutral a).2, and_self], fun x ⟨h, k⟩ => d.injective <| by
    rw [d.commutative x a] at k
    have h := congrArg v h
    have k := congrArg v k
    rw [d.same, d.same] at h k
    rcases (abs_eq (d.positive a)).mp h with h | h <;> rcases (abs_eq (d.positive x)).mp k with k | k
    · linarith
    · have : v a - v x = 0 := abs_eq_zero.mp (by linarith)
      linarith
    · have : v a - v x = 0 := abs_eq_zero.mp (by linarith)
      linarith
    · have : v a - v x = 0 := abs_eq_zero.mp (by linarith)
      linarith⟩

/-! What fails, with two more elements, u and 2u. -/
section
variable {u w : S} (hu : 0 < v u) (hw : v w = 2 * v u)
include hu

theorem ne : u ≠ zero := fun h => by rw [h, d.zero] at hu; exact lt_irrefl _ hu
theorem not_centerless : ¬ Centerless f :=
  Binary.not_centerless d.neutral (d.commutative u) (d.ne hu)
theorem not_leftAbsorbant : ¬ LeftAbsorbant f := fun ⟨z, h⟩ => d.ne hu <| by
  obtain rfl : zero = z := (d.self z).symm.trans (h z)
  exact (d.neutral u).2.symm.trans (h u)
theorem not_rightAbsorbant : ¬ RightAbsorbant f := fun ⟨z, h⟩ =>
  d.not_leftAbsorbant hu ⟨z, fun a => (d.commutative z a).trans (h a)⟩
theorem not_absorbant : ¬ Absorbant f := fun ⟨z, h⟩ => d.not_leftAbsorbant hu ⟨z, fun a => (h a).2⟩
theorem not_idempotent : ¬ Idempotent f := fun h => d.ne hu ((h u).symm.trans (d.self u))
theorem not_conservative : ¬ Conservative f := fun h =>
  d.ne hu (((h u u).elim Eq.symm Eq.symm).trans (d.self u))
theorem not_leftZeropotent : ¬ LeftZeropotent f := fun h => d.ne hu <| by
  have := h u u; rwa [d.self, (d.neutral u).1] at this
theorem not_rightZeropotent : ¬ RightZeropotent f := fun h => d.ne hu <| by
  have := h u u; rwa [d.self, (d.neutral u).2] at this
theorem not_leftUnar : ¬ LeftUnar f := fun h => d.ne hu <| by
  have := h u zero u; rwa [d.self, (d.neutral u).1] at this
theorem not_rightUnar : ¬ RightUnar f := fun h => d.ne hu <| by
  have := h u zero u; rwa [d.self, (d.neutral u).2] at this
theorem not_leftZero : ¬ LeftZero f := fun h => d.ne hu ((d.neutral u).2.symm.trans (h zero u))
theorem not_rightZero : ¬ RightZero f := fun h => d.ne hu ((d.neutral u).1.symm.trans (h u zero))
theorem not_leftAutodistributive : ¬ LeftAutodistributive f := fun h => d.ne hu <| by
  have := h u zero zero; rwa [d.self, d.self, (d.neutral u).1] at this
theorem not_rightAutodistributive : ¬ RightAutodistributive f := fun h => d.ne hu <| by
  have := h u zero zero; rwa [d.self, d.self, (d.neutral u).2] at this
theorem not_central : ¬ Central f := fun h => d.ne hu <| by
  have := h zero zero u; rwa [d.self, (d.neutral u).2, (d.neutral u).2] at this

include hw
theorem half : f u w = u := d.injective (by
  rw [d.same, hw, show v u - 2 * v u = -v u by ring, abs_neg, abs_of_pos hu])
theorem half' : f w u = u := (d.commutative w u).trans (d.half hu hw)
theorem double_ne : w ≠ zero := fun h => by rw [h, d.zero] at hw; linarith
theorem not_leftCancellative : ¬ LeftCancellative f := fun h =>
  d.double_ne hu hw (h u w zero ((d.half hu hw).trans (d.neutral u).1.symm))
theorem not_rightCancellative : ¬ RightCancellative f := fun h =>
  d.double_ne hu hw (h u w zero ((d.half' hu hw).trans (d.neutral u).2.symm))
theorem not_leftAlternative : ¬ LeftAlternative f := fun h => d.double_ne hu hw <| by
  have := h u w; rwa [d.half hu hw, d.self, (d.neutral w).2] at this
theorem not_rightAlternative : ¬ RightAlternative f := fun h => d.double_ne hu hw <| by
  have := h u w; rw [d.half' hu hw, d.self, (d.neutral w).1] at this; exact this.symm
theorem not_associative : ¬ Associative f := fun h => d.not_leftAlternative hu hw fun a b => h a a b
theorem not_moufang : ¬ Moufang f := fun h => d.double_ne hu hw <| by
  have := h w u u
  rwa [d.half' hu hw, d.self, d.half hu hw, d.self, (d.neutral w).1] at this
theorem not_leftSemimedial : ¬ LeftSemimedial f := fun h => d.double_ne hu hw <| by
  have := h u zero w
  rwa [d.half hu hw, d.self, (d.neutral w).2, (d.neutral w).2, (d.neutral u).1, d.self] at this
theorem not_rightSemimedial : ¬ RightSemimedial f := fun h => d.double_ne hu hw <| by
  have := h u zero w
  rwa [d.half' hu hw, d.self, (d.neutral w).2, (d.neutral w).1, (d.neutral u).2, d.self] at this
theorem not_medial : ¬ Medial f := fun h => d.not_leftSemimedial hu hw fun a b c => h a a b c
/-- 0 and 2u are both at the distance u from u. -/
theorem not_leftDivisible : ¬ LeftDivisible f := fun h => d.double_ne hu hw <| by
  obtain ⟨x, _, k⟩ := h u u; exact (k w (d.half' hu hw)).trans (k zero (d.neutral u).2).symm
theorem not_rightDivisible : ¬ RightDivisible f := fun h => d.double_ne hu hw <| by
  obtain ⟨x, _, k⟩ := h u u; exact (k w (d.half hu hw)).trans (k zero (d.neutral u).1).symm
end

/-- a + b is at the distance b from a, when it is one of the numbers. -/
theorem reaches (add : ∀ a b, ∃ c, v c = v a + v b) (a b : S) : ∃ x, f x a = b := by
  obtain ⟨c, h⟩ := add a b
  exact ⟨c, d.injective (by rw [d.same, h, add_sub_cancel_left, abs_of_nonneg (d.positive b)])⟩
theorem reaches' (add : ∀ a b, ∃ c, v c = v a + v b) (a b : S) : ∃ x, f a x = b := by
  obtain ⟨x, h⟩ := d.reaches add a b; exact ⟨x, (d.commutative a x).trans h⟩

end Distance

/-! ### Numbers of all signs, complex ones included

The result is never negative, so no a gives −1. -/

structure Signed {S K : Type*} [RCLike K] (f : S → S → S) (v : S → K) (zero one minus : S) : Prop where
  injective : ∀ {a b}, v a = v b → a = b
  same : ∀ a b, v (f a b) = (‖v a - v b‖ : ℝ)
  zero : v zero = 0
  one : v one = 1
  minus : v minus = -1

namespace Signed
variable {S K : Type*} [RCLike K] {f : S → S → S} {v : S → K} {zero one minus : S}
  (d : Signed f v zero one minus)
include d

theorem closed : Closed f := fun _ _ => ⟨_, rfl⟩
theorem wellDefined : WellDefined f := by rintro a b c d rfl rfl; rfl
theorem commutative : Commutative f := fun a b => d.injective (by rw [d.same, d.same, norm_sub_rev])
theorem flexible : Flexible f := fun a b => by rw [d.commutative, d.commutative a b]
theorem self (a : S) : f a a = zero := d.injective (by rw [d.same, d.zero, sub_self, norm_zero, RCLike.ofReal_zero])
theorem unipotent : Unipotent f := fun a b => (d.self a).trans (d.self b).symm
theorem never (a b : S) : f a b ≠ minus := fun h => by
  have := congrArg RCLike.re (congrArg v h)
  rw [d.same, d.minus, RCLike.ofReal_re, map_neg, RCLike.one_re] at this
  linarith [norm_nonneg (v a - v b)]
theorem ne : one ≠ zero := fun h => by
  have := congrArg v h; rw [d.one, d.zero] at this; exact one_ne_zero this
theorem at_zero : f zero one = one := d.injective (by simp [d.same, d.zero, d.one])
theorem at_zero' : f one zero = one := (d.commutative _ _).trans d.at_zero
theorem at_minus : f zero minus = one := d.injective (by simp [d.same, d.zero, d.one, d.minus])
theorem at_minus' : f minus zero = one := (d.commutative _ _).trans d.at_minus
/-- The distance between 1 and −1. -/
theorem far : v (f one minus) = 2 := by
  rw [d.same, d.one, d.minus, show (1 : K) - -1 = 2 by norm_num, RCLike.norm_ofNat, RCLike.ofReal_ofNat]
theorem far_ne : f one minus ≠ zero := fun h => by
  have := congrArg v h; rw [d.far, d.zero] at this; exact two_ne_zero this
theorem far_ne' : f minus one ≠ zero := fun h => d.far_ne ((d.commutative _ _).trans h)

theorem not_leftUnital : ¬ LeftUnital f := fun ⟨_, h, _⟩ => d.never _ _ (h minus)
theorem not_rightUnital : ¬ RightUnital f := fun ⟨_, h, _⟩ => d.never _ _ (h minus)
theorem no_neutral (e : S) : ¬ Neutral f e := fun h => d.never _ _ (h minus).1
theorem not_unital : ¬ Unital f := fun ⟨e, h, _⟩ => d.no_neutral e h
theorem not_inversible : ¬ Inversible f := fun ⟨e, h, _⟩ => d.no_neutral e h
theorem not_leftInversible : ¬ LeftInversible f := fun ⟨e, h, _⟩ => d.no_neutral e h
theorem not_rightInversible : ¬ RightInversible f := fun ⟨e, h, _⟩ => d.no_neutral e h
theorem not_weaklyInversible : ¬ WeaklyInversible f := fun ⟨_, h, _⟩ =>
  h.elim (fun h => d.never _ _ (h minus)) fun h => d.never _ _ (h minus)
theorem not_centerless : ¬ Centerless f := fun ⟨e, h, _⟩ => d.no_neutral e h
theorem not_anticommutative : ¬ Anticommutative f := fun ⟨e, h, _⟩ => d.no_neutral e h
theorem not_leftAnticommutative : ¬ LeftAnticommutative f := fun ⟨e, h, _⟩ => d.no_neutral e h
theorem not_rightAnticommutative : ¬ RightAnticommutative f := fun ⟨e, h, _⟩ => d.no_neutral e h
theorem not_periodic : ¬ Periodic f := fun ⟨e, h, _⟩ => d.no_neutral e h
theorem not_regular : ¬ Regular f := fun h => by obtain ⟨_, h⟩ := h minus; exact d.never _ _ h
theorem not_uniquelyRegular : ¬ UniquelyRegular f := fun h => by
  obtain ⟨_, h, _⟩ := h minus; exact d.never _ _ h.1
theorem not_leftCancellative : ¬ LeftCancellative f := fun h =>
  d.never zero one (d.at_zero.trans (h zero one minus (d.at_zero.trans d.at_minus.symm)))
theorem not_rightCancellative : ¬ RightCancellative f := fun h =>
  d.never zero one (d.at_zero.trans (h zero one minus (d.at_zero'.trans d.at_minus'.symm)))
theorem not_leftAlternative : ¬ LeftAlternative f := fun h => d.far_ne' <| by
  have := h minus zero; rw [d.self, d.self, d.at_minus'] at this; exact this.symm
theorem not_rightAlternative : ¬ RightAlternative f := fun h => d.far_ne <| by
  have := h minus zero; rwa [d.self, d.self, d.at_minus] at this
theorem not_associative : ¬ Associative f := fun h => d.not_leftAlternative fun a b => h a a b
theorem not_leftAbsorbant : ¬ LeftAbsorbant f := fun ⟨z, h⟩ => d.ne <| by
  obtain rfl : zero = z := (d.self z).symm.trans (h z)
  exact d.at_zero.symm.trans (h one)
theorem not_rightAbsorbant : ¬ RightAbsorbant f := fun ⟨z, h⟩ =>
  d.not_leftAbsorbant ⟨z, fun a => (d.commutative z a).trans (h a)⟩
theorem not_absorbant : ¬ Absorbant f := fun ⟨z, h⟩ => d.not_leftAbsorbant ⟨z, fun a => (h a).2⟩
theorem not_idempotent : ¬ Idempotent f := fun h => d.never _ _ (h minus)
theorem not_conservative : ¬ Conservative f := fun h =>
  (h minus minus).elim (d.never _ _) (d.never _ _)
theorem not_leftZeropotent : ¬ LeftZeropotent f := fun h => d.ne <| by
  have := h one one; rwa [d.self, d.at_zero'] at this
theorem not_rightZeropotent : ¬ RightZeropotent f := fun h => d.ne <| by
  have := h one one; rwa [d.self, d.at_zero] at this
theorem not_leftUnar : ¬ LeftUnar f := fun h => d.ne <| by
  have := h zero one zero; rwa [d.self, d.at_zero] at this
theorem not_rightUnar : ¬ RightUnar f := fun h => d.ne <| by
  have := h zero one zero; rwa [d.self, d.at_zero'] at this
theorem not_leftZero : ¬ LeftZero f := fun h => d.never _ _ (h minus one)
theorem not_rightZero : ¬ RightZero f := fun h => d.never _ _ (h one minus)
theorem not_leftAutodistributive : ¬ LeftAutodistributive f := fun h => d.ne <| by
  have := h one zero zero; rwa [d.self, d.self, d.at_zero'] at this
theorem not_rightAutodistributive : ¬ RightAutodistributive f := fun h => d.ne <| by
  have := h one zero zero; rwa [d.self, d.self, d.at_zero] at this
theorem not_moufang : ¬ Moufang f := fun h => d.far_ne <| by
  have := h zero one minus
  rw [d.at_minus, d.self, d.self, d.at_zero, d.at_zero'] at this; exact this.symm
theorem from_far : v (f zero (f one minus)) = 2 := by
  rw [d.same, d.far, d.zero, zero_sub, norm_neg, RCLike.norm_ofNat, RCLike.ofReal_ofNat]
theorem not_leftSemimedial : ¬ LeftSemimedial f := fun h => by
  have := h zero one minus
  rw [d.self, d.at_zero, d.at_minus, d.self] at this
  have := congrArg v this; rw [d.from_far, d.zero] at this; exact two_ne_zero this
theorem not_rightSemimedial : ¬ RightSemimedial f := fun h => by
  have := h zero one minus
  rw [d.self, d.at_zero', d.at_minus', d.self, d.commutative] at this
  have := congrArg v this; rw [d.from_far, d.zero] at this; exact two_ne_zero this
theorem not_medial : ¬ Medial f := fun h => d.not_leftSemimedial fun a b c => h a a b c
theorem not_jordanIdentity : ¬ JordanIdentity f := fun h => by
  have := h one minus
  rw [d.self, d.at_minus', d.self, d.commutative] at this
  have := congrArg v this; rw [d.from_far, d.zero] at this; exact two_ne_zero this
theorem not_central : ¬ Central f := fun h => d.never _ _ (h zero minus zero)
theorem not_leftDivisible : ¬ LeftDivisible f := fun h => by
  obtain ⟨_, h, _⟩ := h zero minus; exact d.never _ _ h
theorem not_rightDivisible : ¬ RightDivisible f := fun h => by
  obtain ⟨_, h, _⟩ := h zero minus; exact d.never _ _ h
/-- From −1, the powers are −1, 0, 1, 2… -/
theorem not_powerAssociative : ¬ PowerAssociative f := fun h => by
  have : f (f minus minus) (f minus minus) = f (f (f minus minus) minus) minus := h minus 1 1
  rw [d.self, d.self, d.at_minus] at this; exact d.far_ne this.symm

end Signed
end Odbas.Distances
