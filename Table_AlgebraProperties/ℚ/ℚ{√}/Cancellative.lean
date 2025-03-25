import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Basic
import Mathlib.Tactic.Linarith

def sqrt_mul (a b : ℝ) : ℝ := Real.sqrt (a * b)

example : ∀ (a b c : ℝ), a > 0 → sqrt_mul a b = sqrt_mul a c → b = c := by
  intro a b c
  intro a_pos
  intro h

  --Goal is b = c

  -- To test this and test its truth-ness, take some values and demonstrate.
  -- Assume for contradiction that they are not then test
  have squareSides: a * b = a * c := by
    rw [← Real.sq_eq_sq (Real.sqrt_nonneg (a * b : ℝ)) (Real.sqrt_nonneg (a * c : ℝ))] at h
    rw[Real.sq_sqrt (mul_nonneg (by assumption) (Real.coe_nonneg ))] at h
    rw[Real.sq_sqrt (mul_nonneg (by assumption) (Real.coe_nonneg ))] at h
    exact h

  -- If this then we can rewrite the equation for it to be cancelled.

  have not_equal_null : a ≠ 0 := by
    cases Classical.em (a = 0)
    case inl p =>
      have num_greater_0: a > 0 := a_pos
      exact absurd p num_greater_0
    case inr p =>
      exact p
    simp

  -- Cancel by division
  have divided: b = c := by
      exact mul_cancel_left (Real.ne_of_pos a_pos) squareSides

  -- By cancelling it has to be true
  exact divided
