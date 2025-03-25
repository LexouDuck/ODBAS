import Mathlib.Data.Rat.Basic

def rat_div (a b : ℚ) : ℚ := a * (1 / b)

example (a b : ℚ) : (rat_div a b) * b = a * (b * b) := by
  simp [rat_div]
  rw [mul_assoc]
  have h : 1 / b * b = 1 := by
    rw [inv_mul_cancel (by {intro h; apply Rat.zero_ne_one h})]
  rw [h, mul_one]

-- Check the full flexible property: (a * b) * c = a * (b * c)
example (a b c : ℚ) : (rat_div a b) * c = a * (b * c) := by
  simp [rat_div]
  rw [mul_assoc]
  rw [mul_assoc]


example : ¬ ((rat_div 1 2) * 3 = (1 : ℚ) * (rat_div 2 3)) := by
  simp [rat_div]
  norm_num
  intro h
  contradiction
