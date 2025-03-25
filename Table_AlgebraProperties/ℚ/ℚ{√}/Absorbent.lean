import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Basic
import Mathlib.Tactic.Linarith

def sqrt_mul (a b : ℝ) : ℝ := Real.sqrt (a * b)

-- for ALL `a`, `sqrt_mul z a = z`. If z is an absorbent element then, the property exists.

example : ¬ (∃ (z : ℚ), ∀ (a : ℚ), sqrt_mul (z : ℝ) (a : ℝ) = (z : ℝ)) := by
  push_neg
  intro z

  -- If a = (1: ℝ) != 0 and sqrt_mul (z: ℝ) (a: ℝ) != (z: ℝ)

  use 1
  simp [sqrt_mul]
  intro h

  -- This reduces our case to:  Real.sqrt (z * 1) = z.

  -- Rearrange so there sqrt z = z, by removing mult by one since it equal to one
  have sqrt_z_eq_z : Real.sqrt (z:ℝ) = z := by
      rw[one_mul (z:ℝ)] at h
      exact h

  have sqrt_0_eq_0 : (z : ℝ) = 0 := by
    have eqZeroOrOne : (z:ℝ) = 0 ∨ (z:ℝ) = 1 := by
      have h_sq : (z:ℝ) * (z:ℝ) = (z:ℝ) := by
        rw[← Real.sq_eq_sq (Real.sqrt_nonneg (z:ℝ)) (Real.sqrt_nonneg (z:ℝ))] at sqrt_z_eq_z
        rw[Real.sq_sqrt (Real.mul_nonneg Real.coe_nonneg Real.coe_nonneg)] at sqrt_z_eq_z
        exact sqrt_z_eq_z
      rw [mul_eq_zero] at h_sq
      cases h_sq
      case inl h =>
        left
        exact h
      case inr h =>
        rw [Real.mul_eq_one_iff] at h_sq
        right
        cases h_sq
        case inl h1 h2 =>
          have eq_unit:  (z:ℝ) = 1 ∧ (z:ℝ) = 1 := by
            constructor
            exact h1
            exact h2
          rw[And.right eq_unit]
          exact Eq.symm  (And.left eq_unit)
