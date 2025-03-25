import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Basic

def sqrt_mul (a b : ℝ) : ℝ := Real.sqrt (a * b)

-- Show that the commutative property holds: a * b = b * a.
example : ∀ (a b : ℝ), sqrt_mul a b = sqrt_mul b a := by
  intro a b
  simp [sqrt_mul]
  -- The goal is now Real.sqrt (a * b) = Real.sqrt (b * a)
  rw [mul_comm]
