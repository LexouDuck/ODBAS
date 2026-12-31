import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Odbas.Binary

/-! Proofs for the means, on any set of numbers that has them.

`v` is what goes from the set to a field: the number itself, or its reciprocal. So the harmonic mean of
positive numbers is an arithmetic mean too, seen through `v a = a⁻¹`. -/

namespace Odbas.Averages
set_option linter.unusedSectionVars false
open Binary

/-- An operation for which a ○ a = a, and that can be made in any order. -/
structure Average {S : Type*} (f : S → S → S) : Prop where
  commutative : Commutative f
  idempotent : Idempotent f
  medial : Medial f

section
variable {S : Type*} {f : S → S → S}

theorem closed : Closed f := fun _ _ => ⟨_, rfl⟩
theorem wellDefined : WellDefined f := by rintro a b c d rfl rfl; rfl

variable (m : Average f)
include m
theorem commutative : Commutative f := m.commutative
theorem idempotent : Idempotent f := m.idempotent
theorem medial : Medial f := m.medial
theorem flexible : Flexible f := fun a b => by rw [m.commutative, m.commutative a b]
theorem leftSemimedial : LeftSemimedial f := fun a b c => m.medial a a b c
theorem rightSemimedial : RightSemimedial f := fun a b c => m.medial b c a a
theorem leftAutodistributive : LeftAutodistributive f := fun a b c => by
  have := m.medial a a b c; rwa [m.idempotent] at this
theorem rightAutodistributive : RightAutodistributive f := fun a b c => by
  have := m.medial b c a a; rwa [m.idempotent] at this
theorem jordanIdentity : JordanIdentity f := fun a b => by
  rw [m.idempotent, m.commutative, m.commutative a b]
theorem regular : Regular f := fun a => ⟨a, by rw [m.idempotent, m.idempotent]⟩
end

/-! ### The arithmetic mean -/

/-- `f` is the arithmetic mean, for the numbers that `v` gives. There are two of them at least. -/
structure Mean {S K : Type*} [Field K] (f : S → S → S) (v : S → K) (p q : S) : Prop where
  injective : ∀ {a b}, v a = v b → a = b
  same : ∀ a b, v (f a b) = (v a + v b) / 2
  two : p ≠ q

namespace Mean
variable {S K : Type*} [Field K] [CharZero K] {f : S → S → S} {v : S → K} {p q : S} (m : Mean f v p q)
include m

theorem average : Average f where
  commutative a b := m.injective (by rw [m.same, m.same, add_comm])
  idempotent a := m.injective (by rw [m.same]; ring)
  medial a b c d := m.injective (by simp only [m.same]; ring)
theorem leftCancellative : LeftCancellative f := fun a b c h => m.injective <| by
  have := congrArg v h; simp only [m.same] at this; linear_combination 2 * this
theorem rightCancellative : RightCancellative f := fun a b c h => m.injective <| by
  have := congrArg v h; simp only [m.same] at this; linear_combination 2 * this
/-- Only a has the mean a with a. -/
theorem strict {a b : S} (h : f a b = a) : b = a := m.injective <| by
  have := congrArg v h; rw [m.same] at this; linear_combination 2 * this
theorem strict' {a b : S} (h : f b a = a) : b = a :=
  m.strict ((m.average.commutative a b).trans h)
theorem uniquelyRegular : UniquelyRegular f := fun a =>
  ⟨a, by simp only [m.average.idempotent, and_self], fun _ h => m.strict (m.strict' h.1)⟩

theorem not_leftUnital : ¬ LeftUnital f := fun ⟨_, h, _⟩ =>
  m.two ((m.strict' (h p)).symm.trans (m.strict' (h q)))
theorem not_rightUnital : ¬ RightUnital f := fun ⟨_, h, _⟩ =>
  m.two ((m.strict (h p)).symm.trans (m.strict (h q)))
theorem no_neutral (e : S) : ¬ Neutral f e := fun h =>
  m.two ((m.strict (h p).1).symm.trans (m.strict (h q).1))
theorem not_unital : ¬ Unital f := fun ⟨e, h, _⟩ => m.no_neutral e h
theorem not_inversible : ¬ Inversible f := fun ⟨e, h, _⟩ => m.no_neutral e h
theorem not_leftInversible : ¬ LeftInversible f := fun ⟨e, h, _⟩ => m.no_neutral e h
theorem not_rightInversible : ¬ RightInversible f := fun ⟨e, h, _⟩ => m.no_neutral e h
theorem not_weaklyInversible : ¬ WeaklyInversible f := fun ⟨_, h, _⟩ => m.two <| h.elim
  (fun h => (m.strict' (h p)).symm.trans (m.strict' (h q)))
  fun h => (m.strict (h p)).symm.trans (m.strict (h q))
theorem not_centerless : ¬ Centerless f := fun ⟨e, h, _⟩ => m.no_neutral e h
theorem not_anticommutative : ¬ Anticommutative f := fun ⟨e, h, _⟩ => m.no_neutral e h
theorem not_leftAnticommutative : ¬ LeftAnticommutative f := fun ⟨e, h, _⟩ => m.no_neutral e h
theorem not_rightAnticommutative : ¬ RightAnticommutative f := fun ⟨e, h, _⟩ => m.no_neutral e h
theorem not_periodic : ¬ Periodic f := fun ⟨e, h, _⟩ => m.no_neutral e h
theorem not_leftAbsorbant : ¬ LeftAbsorbant f := fun ⟨_, h⟩ =>
  m.two ((m.strict (h p)).trans (m.strict (h q)).symm)
theorem not_rightAbsorbant : ¬ RightAbsorbant f := fun ⟨_, h⟩ =>
  m.two ((m.strict' (h p)).trans (m.strict' (h q)).symm)
theorem not_absorbant : ¬ Absorbant f := fun ⟨z, h⟩ => m.not_leftAbsorbant ⟨z, fun a => (h a).2⟩
theorem not_unipotent : ¬ Unipotent f := fun h => m.two <| by
  have := h p q; rwa [m.average.idempotent, m.average.idempotent] at this
theorem not_leftZeropotent : ¬ LeftZeropotent f := fun h => m.two <| by
  have := h q p; rw [m.average.idempotent] at this; exact m.strict' this
theorem not_rightZeropotent : ¬ RightZeropotent f := fun h => m.two <| by
  have := h q p; rw [m.average.idempotent] at this; exact m.strict this
theorem not_leftUnar : ¬ LeftUnar f := fun h => m.two <| by
  have := h q p q; rw [m.average.idempotent] at this; exact m.strict this
theorem not_rightUnar : ¬ RightUnar f := fun h => m.two <| by
  have := h q p q; rw [m.average.idempotent] at this; exact m.strict' this
theorem not_leftZero : ¬ LeftZero f := fun h => m.two (m.strict (h q p))
theorem not_rightZero : ¬ RightZero f := fun h => m.two (m.strict' (h p q))
theorem not_conservative : ¬ Conservative f := fun h =>
  m.two ((h p q).elim (fun h => (m.strict h).symm) m.strict')
theorem not_leftAlternative : ¬ LeftAlternative f := fun h => m.two <| m.injective <| by
  have := congrArg v (h p q); simp only [m.same] at this; linear_combination -4 * this
theorem not_rightAlternative : ¬ RightAlternative f := fun h => m.two <| m.injective <| by
  have := congrArg v (h p q); simp only [m.same] at this; linear_combination 4 * this
theorem not_associative : ¬ Associative f := fun h => m.not_leftAlternative fun a b => h a a b
theorem not_moufang : ¬ Moufang f := fun h => m.two <| m.injective <| by
  have := congrArg v (h p p q); simp only [m.same] at this; linear_combination (8 / 3) * this
theorem not_central : ¬ Central f := fun h =>
  m.two (by have := h p p q; rw [m.average.idempotent] at this; exact (m.strict (m.strict this)).symm)

/-- For the numbers that go on for ever on both sides, −2b + a among them. -/
theorem leftDivisible (s : ∀ x, ∃ a, v a = x) : LeftDivisible f := fun a b => by
  obtain ⟨x, h⟩ := s (2 * v b - v a)
  refine ⟨x, m.injective (by rw [m.same, h]; ring), fun y k => m.injective ?_⟩
  have := congrArg v k; rw [m.same] at this; rw [h]; linear_combination 2 * this
theorem rightDivisible (s : ∀ x, ∃ a, v a = x) : RightDivisible f := fun a b => by
  obtain ⟨x, h, u⟩ := m.leftDivisible s a b
  exact ⟨x, (m.average.commutative a x).trans h, fun y k => u y ((m.average.commutative y a).trans k)⟩
/-- For the others: some a and b for which 2b − a is not one of them. -/
theorem not_leftDivisible {a b : S} (h : ∀ x, v x ≠ 2 * v b - v a) : ¬ LeftDivisible f := fun k => by
  obtain ⟨x, k, _⟩ := k a b
  have := congrArg v k; rw [m.same] at this; exact h x (by linear_combination 2 * this)
theorem not_rightDivisible {a b : S} (h : ∀ x, v x ≠ 2 * v b - v a) : ¬ RightDivisible f := fun k => by
  obtain ⟨x, k, _⟩ := k a b
  have := congrArg v k; rw [m.same] at this; exact h x (by linear_combination 2 * this)

end Mean

/-! ### Means that have a zero

On the numbers from 0 up, the harmonic and the geometric mean are 0 as soon as one of the two numbers is.
What follows does not depend on which of the two it is. -/

structure Zeroed {S : Type*} (f : S → S → S) (zero p q : S) : Prop where
  average : Average f
  takes : ∀ a, f zero a = zero
  cancel : ∀ {a b c}, a ≠ zero → f a b = f a c → b = c
  one : p ≠ zero
  half : q ≠ zero
  two : p ≠ q

namespace Zeroed
variable {S : Type*} {f : S → S → S} {zero p q : S} (m : Zeroed f zero p q)
include m

theorem takes' (a : S) : f a zero = zero := (m.average.commutative _ _).trans (m.takes a)
theorem leftAbsorbant : LeftAbsorbant f := ⟨zero, m.takes⟩
theorem rightAbsorbant : RightAbsorbant f := ⟨zero, m.takes'⟩
theorem absorbant : Absorbant f := ⟨zero, fun a => ⟨m.takes' a, m.takes a⟩⟩
/-- 0 aside, only a has the mean a with a. -/
theorem strict {a b : S} (h : a ≠ zero) (k : f a b = a) : b = a :=
  m.cancel h (k.trans (m.average.idempotent a).symm)
theorem strict' {a b : S} (h : a ≠ zero) (k : f b a = a) : b = a :=
  m.strict h ((m.average.commutative a b).trans k)
/-- Two numbers that are not 0 do not have the mean 0. -/
theorem product {a b : S} (ha : a ≠ zero) (hb : b ≠ zero) : f a b ≠ zero := fun h =>
  hb (m.cancel ha (h.trans (m.takes' a).symm))
theorem not_one_sided {e : S} (h : (∀ a, f e a = a) ∨ ∀ a, f a e = a) : False :=
  m.two <| h.elim (fun h => (m.strict' m.one (h p)).symm.trans (m.strict' m.half (h q)))
    fun h => (m.strict m.one (h p)).symm.trans (m.strict m.half (h q))
theorem not_leftUnital : ¬ LeftUnital f := fun ⟨_, h, _⟩ => m.not_one_sided (.inl h)
theorem not_rightUnital : ¬ RightUnital f := fun ⟨_, h, _⟩ => m.not_one_sided (.inr h)
theorem no_neutral (e : S) : ¬ Neutral f e := fun h => m.not_one_sided (.inr fun a => (h a).1)
theorem not_unital : ¬ Unital f := fun ⟨e, h, _⟩ => m.no_neutral e h
theorem not_inversible : ¬ Inversible f := fun ⟨e, h, _⟩ => m.no_neutral e h
theorem not_leftInversible : ¬ LeftInversible f := fun ⟨e, h, _⟩ => m.no_neutral e h
theorem not_rightInversible : ¬ RightInversible f := fun ⟨e, h, _⟩ => m.no_neutral e h
theorem not_weaklyInversible : ¬ WeaklyInversible f := fun ⟨_, h, _⟩ => m.not_one_sided h
theorem not_centerless : ¬ Centerless f := fun ⟨e, h, _⟩ => m.no_neutral e h
theorem not_anticommutative : ¬ Anticommutative f := fun ⟨e, h, _⟩ => m.no_neutral e h
theorem not_leftAnticommutative : ¬ LeftAnticommutative f := fun ⟨e, h, _⟩ => m.no_neutral e h
theorem not_rightAnticommutative : ¬ RightAnticommutative f := fun ⟨e, h, _⟩ => m.no_neutral e h
theorem not_periodic : ¬ Periodic f := fun ⟨e, h, _⟩ => m.no_neutral e h
theorem uniquelyRegular : UniquelyRegular f := fun a =>
  ⟨a, by simp only [m.average.idempotent, and_self], fun x ⟨h, k⟩ => by
    by_cases z : a = zero
    · subst z; rw [m.takes', m.takes] at k; exact k.symm
    · exact m.strict z (m.strict' z h)⟩
theorem not_leftCancellative : ¬ LeftCancellative f := fun h =>
  m.one.symm (h zero zero p ((m.takes _).trans (m.takes _).symm))
theorem not_rightCancellative : ¬ RightCancellative f := fun h =>
  m.one.symm (h zero zero p ((m.takes' _).trans (m.takes' _).symm))
theorem not_unipotent : ¬ Unipotent f := fun h => m.one.symm <| by
  have := h zero p; rwa [m.average.idempotent, m.average.idempotent] at this
theorem not_leftZeropotent : ¬ LeftZeropotent f := fun h => m.one.symm <| by
  have := h p zero; rwa [m.average.idempotent, m.takes] at this
theorem not_rightZeropotent : ¬ RightZeropotent f := fun h => m.one.symm <| by
  have := h p zero; rwa [m.average.idempotent, m.takes'] at this
theorem not_leftUnar : ¬ LeftUnar f := fun h => m.one.symm <| by
  have := h p zero p; rwa [m.average.idempotent, m.takes'] at this
theorem not_rightUnar : ¬ RightUnar f := fun h => m.one.symm <| by
  have := h p zero p; rwa [m.average.idempotent, m.takes] at this
theorem not_leftZero : ¬ LeftZero f := fun h => m.one.symm ((m.takes' p).symm.trans (h p zero))
theorem not_rightZero : ¬ RightZero f := fun h => m.one.symm ((m.takes p).symm.trans (h zero p))
theorem not_conservative : ¬ Conservative f := fun h =>
  m.two ((h p q).elim (fun h => (m.strict m.one h).symm) (m.strict' m.half))
theorem not_leftAlternative : ¬ LeftAlternative f := fun h => m.two <| by
  have := h p q; rw [m.average.idempotent] at this
  exact m.strict' m.half (m.cancel m.one this).symm
theorem not_rightAlternative : ¬ RightAlternative f := fun h => m.not_leftAlternative fun a b => by
  have := h a b
  rwa [m.average.commutative _ a, m.average.commutative b a, m.average.commutative b, eq_comm] at this
theorem not_associative : ¬ Associative f := fun h => m.not_leftAlternative fun a b => h a a b
theorem not_moufang : ¬ Moufang f := fun h => m.two <| by
  have := h p q p
  rw [m.average.idempotent, m.average.commutative q p, m.average.commutative (f (f p q) p) p] at this
  -- the mean x of p and q is that of x and p, so that x is p
  have := m.strict (m.product m.one m.half) (m.cancel m.one this).symm
  exact (m.strict m.one this.symm).symm
theorem not_central : ¬ Central f := fun h => m.one.symm <| by
  have := h zero p zero; rwa [m.takes, m.takes] at this
theorem not_leftDivisible : ¬ LeftDivisible f := fun h => m.one.symm <| by
  obtain ⟨x, h, _⟩ := h zero p; exact (m.takes' x).symm.trans h
theorem not_rightDivisible : ¬ RightDivisible f := fun h => m.one.symm <| by
  obtain ⟨x, h, _⟩ := h zero p; exact (m.takes x).symm.trans h

end Zeroed

/-! ### The harmonic mean of numbers from 0 up

It is 0 as soon as one of the two is. Lean says so of 2 × 0 × 0 / (0 + 0) too, as 0 / 0 is 0 for it: it is
also the limit of the mean of a and b when both go to 0. -/

structure Harmonic {S K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (f : S → S → S)
    (v : S → K) (zero half one : S) : Prop where
  injective : ∀ {a b}, v a = v b → a = b
  same : ∀ a b, v (f a b) = 2 * v a * v b / (v a + v b)
  positive : ∀ a, 0 ≤ v a
  zero : v zero = 0
  half : v half = 1 / 2
  one : v one = 1

namespace Harmonic
variable {S K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {f : S → S → S} {v : S → K}
  {zero half one : S} (m : Harmonic f v zero half one)
include m

theorem average : Average f where
  commutative a b := m.injective (by rw [m.same, m.same, add_comm, mul_right_comm])
  idempotent a := m.injective (by
    rw [m.same]
    rcases eq_or_ne (v a) 0 with h | h
    · simp [h]
    · have : v a + v a ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero h
      field_simp; ring)
  medial a b c d := m.injective (by
    simp only [m.same]
    rcases (m.positive a).eq_or_lt with ha | ha
    · simp [← ha]
    rcases (m.positive b).eq_or_lt with hb | hb
    · simp [← hb]
    rcases (m.positive c).eq_or_lt with hc | hc
    · simp [← hc]
    rcases (m.positive d).eq_or_lt with hd | hd
    · simp [← hd]
    field_simp; ring)
theorem takes (a : S) : f zero a = zero := m.injective (by rw [m.same, m.zero]; simp)
theorem takes' (a : S) : f a zero = zero := (m.average.commutative _ _).trans (m.takes a)
theorem cancel {a b c : S} (h : a ≠ zero) (k : f a b = f a c) : b = c := m.injective <| by
  have ha : 0 < v a := (m.positive a).lt_of_ne fun e => h (m.injective (e.symm.trans m.zero.symm))
  have hb := m.positive b
  have hc := m.positive c
  have := congrArg v k
  rw [m.same, m.same, div_eq_div_iff (by positivity) (by positivity)] at this
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (mul_ne_zero ha.ne' ha.ne')) (by linear_combination this)
theorem zeroed : Zeroed f zero one half where
  average := m.average
  takes := m.takes
  cancel := m.cancel
  one h := by have := congrArg v h; rw [m.zero, m.one] at this; norm_num at this
  half h := by have := congrArg v h; rw [m.zero, m.half] at this; norm_num at this
  two h := by have := congrArg v h; rw [m.one, m.half] at this; norm_num at this

end Harmonic
end Odbas.Averages
