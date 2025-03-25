import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Basic

def sqrt_mul (a b : ℝ) : ℝ := Real.sqrt (a * b)

-- (a * b) * b = a * (b * b).
example : ¬ (∀ (a b : ℝ), sqrt_mul (sqrt_mul a b) b = sqrt_mul a (sqrt_mul b b)) := by
  push_neg
  use 1, 2
  simp [sqrt_mul]
  -- Now we need to show that sqrt(sqrt(a*b)*b) != sqrt(a * sqrt(b*b))
  have h1 : Real.sqrt (Real.sqrt (1 * 2) * 2) = Real.sqrt (Real.sqrt 2 * 2) := by rfl
  have h2 : Real.sqrt (1 * Real.sqrt (2 * 2)) = Real.sqrt (Real.sqrt 4) := by rfl
  have h3 : Real.sqrt (Real.sqrt 4) = Real.sqrt 2 := by rfl
  intro h
  have h4 : Real.sqrt (Real.sqrt 2 * 2) = Real.sqrt 2 := by
    rw[h] at h1
    exact h1
  have h5 : Real.sqrt (Real.sqrt 2 * 2) ≠ Real.sqrt 2 := by
    have : 2 > 1 := by norm_num
 
  exact h5
