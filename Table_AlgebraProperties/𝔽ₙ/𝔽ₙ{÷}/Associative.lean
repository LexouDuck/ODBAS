import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Field.Basic

-- Define a non-associative operation using division
def my_div (a b : ℝ) : ℝ := a / b

-- The goal is to check if my_div is associative
example : ¬ (∀ a b c : ℝ, my_div (my_div a b) c = my_div a (my_div b c)) :=
begin
  let a := 1,
  let b := 2,
  let c := 3,

  -- Compute both sides of the equation
  have h1 : my_div (my_div a b) c = (a / b) / c := by rfl,
  have h2 : my_div a (my_div b c) = a / (b / c) := by rfl,

  -- Simplify the expressions
  have h1_simplified : (a / b) / c = 1 / (2 * 3) := by simp [h1],
  have h2_simplified : a / (b / c) = 3 / 2 := by simp [h2],

  -- Check that the results are not equal
  have h_not_equal : (1 / (2 * 3)) ≠ (3 / 2) := by norm_num,

  -- Conclude that the operation is not associative
  exact h_not_equal,
end
