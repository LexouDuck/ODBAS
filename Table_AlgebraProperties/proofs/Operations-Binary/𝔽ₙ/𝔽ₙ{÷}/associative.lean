import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Field.Basic

-- Define a non-associative operation using division
def my_div (a b : ℝ) : ℝ := a / b

-- The goal is to check if my_div is associative
example : ¬ (∀ a b c : ℝ, my_div (my_div a b) c = my_div a (my_div b c)) :=
begin
  -- Step 1: Choose specific values for a, b, and c
  let a := 1,
  let b := 2,
  let c := 3,

  -- Step 2: Write out the two different ways to apply my_div
  -- First, calculate (a / b) / c
  have h1 : my_div (my_div a b) c = (a / b) / c := by rfl,
  -- Then, calculate a / (b / c)
  have h2 : my_div a (my_div b c) = a / (b / c) := by rfl,

  -- Step 3: Simplify each side
  -- Simplify (1 / 2) / 3
  have h1_simplified : (a / b) / c = (1 / 2) / 3 := by simp [h1], 
  -- Simplify 1 / (2 / 3)
  have h2_simplified : a / (b / c) = 1 / (2 / 3) := by simp [h2], 

  -- Step 4: Simplify further to see the actual values
  -- Calculate (1 / 2) / 3, which simplifies to 1 / (2 * 3)
  have h1_result : (1 / 2) / 3 = 1 / (2 * 3), by norm_num,
  -- Calculate 1 / (2 / 3), which simplifies to 3 / 2
  have h2_result : 1 / (2 / 3) = 3 / 2, by norm_num,

  -- Step 5: Show that these results are not equal
  -- 1 / (2 * 3) = 1 / 6, while 3 / 2 = 1.5
  have h_not_equal : (1 / (2 * 3)) ≠ (3 / 2),
  { norm_num }, -- 1/6 is not equal to 3/2

  -- Conclusion: Since we found a counterexample, division is not associative
  exact h_not_equal,
end
