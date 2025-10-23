import Mathlib.Algebra.Ring.Basic

variable {R : Type*} [Ring R]

/-- Subtraction operation in a ring -/
def sub (a b : R) : R := a - b

/-- Idempotent property: a - a = 0 -/
@[simp] lemma sub_self_eq_zero (a : R) : sub a a = 0 := by
  exact sub_self a

/-- Characterization of zero: a - a = a implies a = 0 -/
lemma sub_self_eq_a_implies_zero (a : R) : sub a a = a → a = 0 := by
  intro h
  rw [sub_self_eq_zero] at h
  exact h

/-- Idempotent property extended: (a - a) - (a - a) = 0 -/
lemma sub_sub_idempotent (a : R) : sub (sub a a) (sub a a) = 0 := by
  rw [sub_self_eq_zero, sub_self_eq_zero]

/-- Alternative proof using ring normalization -/
lemma sub_self_eq_a_implies_zero' (a : R) : a - a = a → a = 0 := by
  intro h
  ring_nf at h  -- Normalizes ring expressions
  exact h
