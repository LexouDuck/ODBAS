import Mathlib.Data.Rat.Basic

 variable (a b c : ℚ)

 def op (x y : ℚ) : ℚ := x / y

 example : ¬ ∀ (a b : ℚ), (op (op a b) b) = (op a (op b b)) := by
  push_neg
  use 4, 2
  norm_num

 example : ¬ ∀ (a b c : ℚ), (op (op a b) c) = (op a (op b c)) := by
  push_neg
  use 4, 2, 2
  norm_num
