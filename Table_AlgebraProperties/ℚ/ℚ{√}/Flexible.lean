import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Basic
import Mathlib.Tactic.Linarith

def sqrt_mul (a b : ℝ) : ℝ := Real.sqrt (a * b)

-- Proving  ¬(∀ (a b : ℚ), sqrt_mul (sqrt_mul (a : ℝ) (b : ℝ)) (a : ℝ) = sqrt_mul (a : ℝ) (sqrt_mul (b : ℝ) (a : ℝ))).

example : ¬ (∀ (a b : ℚ), sqrt_mul (sqrt_mul (a : ℝ) (b : ℝ)) (a : ℝ) = sqrt_mul (a : ℝ) (sqrt_mul (b : ℝ) (a : ℝ))) := by
  push_neg
  --Show if there is ever a false expression
  use 1, 2
  simp [sqrt_mul]

  -- Now, we need to prove that  (Real.sqrt (Real.sqrt ((1:ℝ) * (2:ℝ)) * (1:ℝ)) ≠ Real.sqrt ((1:ℝ) * Real.sqrt ((2:ℝ) * (1:ℝ))))

  intro h

  have a_squared_b: Real.sqrt (Real.sqrt(2:ℝ) * (1:ℝ)) = Real.sqrt (Real.sqrt(2:ℝ) * (1:ℝ)) := by rfl
  have d_square_b:  Real.sqrt ((1:ℝ) * Real.sqrt (2:ℝ)) =  Real.sqrt (Real.sqrt 2) := by
    rw [one_mul (Real.sqrt 2)]

  -- This means that sqrt (sqrt 2) must equal zero
  have eqZerO: (Real.sqrt (Real.sqrt 2)): ℝ ≠ (Real.sqrt (Real.sqrt 2)): ℝ := by
    -- Test
    intro p

    have realValue: (Real.sqrt 2:ℝ) = (Real.sqrt 2):ℝ := by
      rw[Real.mul_self_sqrt(by linarith)]
     
  exact eqZerO
