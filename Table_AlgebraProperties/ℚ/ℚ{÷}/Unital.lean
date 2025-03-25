import Mathlib.Data.Rat.Basic

def rat_div (a b : ℚ) : ℚ := a / b

-- Show that (a * b) * c = a * (b * c) does not hold for all a, b, c ∈ ℚ
example : ¬ ∀ (a b c : ℚ), rat_div (rat_div a b) c = rat_div a (rat_div b c) := by
  push_neg
  use 1, 2, 3
  simp [rat_div]
  norm_num -- Simplifies the expression and shows the inequality

-- Show that the unital property (a * b) * b = a * (b * b) does not hold for all a, b ∈ ℚ
example : ¬ ∀ (a b : ℚ), rat_div (rat_div a b) b = rat_div a (rat_div b b) := by
  push_neg
  use 1, 2
  simp [rat_div]
  norm_num
