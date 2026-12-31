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
theorem two : zero ≠ one := fun h => by have := congrArg v h; rw [m.zero, m.one] at this; norm_num at this
theorem leftAbsorbant : LeftAbsorbant f := ⟨zero, m.takes⟩
theorem rightAbsorbant : RightAbsorbant f := ⟨zero, m.takes'⟩
theorem absorbant : Absorbant f := ⟨zero, fun a => ⟨m.takes' a, m.takes a⟩⟩
theorem cancel {a b c : S} (h : a ≠ zero) (k : f a b = f a c) : b = c := m.injective <| by
  have ha : 0 < v a := (m.positive a).lt_of_ne fun e => h (m.injective (e.symm.trans m.zero.symm))
  have hb := m.positive b
  have hc := m.positive c
  have := congrArg v k
  rw [m.same, m.same, div_eq_div_iff (by positivity) (by positivity)] at this
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (mul_ne_zero ha.ne' ha.ne')) (by linear_combination this)
/-- As close to 0 as the other one is, it is never the double of the smallest. -/
theorem not_leftUnital : ¬ LeftUnital f := fun ⟨e, h, _⟩ => by
  have h1 := m.cancel (a := one) m.two.symm
    ((m.average.commutative one e).trans ((h one).trans (m.average.idempotent one).symm))
  have := congrArg v (h half)
  rw [h1, m.same, m.one, m.half] at this; norm_num at this
theorem not_rightUnital : ¬ RightUnital f := fun ⟨e, h, _⟩ => m.not_leftUnital
  ⟨e, fun a => (m.average.commutative e a).trans (h a), fun g k =>
    m.cancel (a := one) m.two.symm ((m.average.commutative one g).trans ((k one).trans (h one).symm))⟩
theorem not_one_sided {e : S} (h : (∀ a, f e a = a) ∨ ∀ a, f a e = a) : False := by
  have h : ∀ a, f a e = a := h.elim (fun h a => (m.average.commutative a e).trans (h a)) id
  have h1 := m.cancel (a := one) m.two.symm ((h one).trans (m.average.idempotent one).symm)
  have := congrArg v (h half)
  rw [h1, m.same, m.one, m.half] at this; norm_num at this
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
    · have := m.cancel z ((m.average.commutative a _).trans (h.trans (m.average.idempotent a).symm))
      exact m.cancel z (this.trans (m.average.idempotent a).symm)⟩
theorem not_leftCancellative : ¬ LeftCancellative f := fun h =>
  m.two (h zero zero one ((m.takes _).trans (m.takes _).symm))
theorem not_rightCancellative : ¬ RightCancellative f := fun h =>
  m.two (h zero zero one ((m.takes' _).trans (m.takes' _).symm))
theorem not_unipotent : ¬ Unipotent f := fun h => m.two <| by
  have := h zero one; rwa [m.average.idempotent, m.average.idempotent] at this
theorem not_leftZeropotent : ¬ LeftZeropotent f := fun h => m.two <| by
  have := h one zero; rwa [m.average.idempotent, m.takes] at this
theorem not_rightZeropotent : ¬ RightZeropotent f := fun h => m.two <| by
  have := h one zero; rwa [m.average.idempotent, m.takes'] at this
theorem not_leftUnar : ¬ LeftUnar f := fun h => m.two <| by
  have := h one zero one; rwa [m.average.idempotent, m.takes'] at this
theorem not_rightUnar : ¬ RightUnar f := fun h => m.two <| by
  have := h one zero one; rwa [m.average.idempotent, m.takes] at this
theorem not_leftZero : ¬ LeftZero f := fun h => m.two ((m.takes' one).symm.trans (h one zero))
theorem not_rightZero : ¬ RightZero f := fun h => m.two ((m.takes one).symm.trans (h zero one))
theorem not_conservative : ¬ Conservative f := fun h => by
  rcases h one half with h | h <;> have := congrArg v h <;> rw [m.same, m.one, m.half] at this <;>
    norm_num at this
theorem not_leftAlternative : ¬ LeftAlternative f := fun h => by
  have := congrArg v (h one half); simp only [m.same, m.one, m.half] at this; norm_num at this
theorem not_rightAlternative : ¬ RightAlternative f := fun h => by
  have := congrArg v (h one half); simp only [m.same, m.one, m.half] at this; norm_num at this
theorem not_associative : ¬ Associative f := fun h => m.not_leftAlternative fun a b => h a a b
theorem not_moufang : ¬ Moufang f := fun h => by
  have := congrArg v (h one one half); simp only [m.same, m.one, m.half] at this; norm_num at this
theorem not_central : ¬ Central f := fun h => m.two <| by
  have := h zero one zero; rwa [m.takes, m.takes] at this
theorem not_leftDivisible : ¬ LeftDivisible f := fun h => m.two <| by
  obtain ⟨x, h, _⟩ := h zero one; exact (m.takes' x).symm.trans h
theorem not_rightDivisible : ¬ RightDivisible f := fun h => m.two <| by
  obtain ⟨x, h, _⟩ := h zero one; exact (m.takes x).symm.trans h

end Harmonic
end Odbas.Averages
