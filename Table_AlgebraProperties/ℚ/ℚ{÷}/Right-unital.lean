import Mathlib.Data.Rat.Basic

 def rat_div (x y : ℚ) : ℚ := x / y

 example (a b : ℚ) (hb : b ≠ 0) : (a / b) / b = a / (b * b) := by
   have h1 : b / b = 1 := div_self hb
   rw [div_div, h1, div_one]

 example (a b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0): (a / b) / c = a / (b * c) := by
   rw [div_div]
   simp [mul_comm]

 example : (1 : ℚ) / 2 / 3 ≠ 1 / (2 / 3) := by
   have : (1 : ℚ) / 2 / 3 = 1 / 6 := by simp
   have : (1 : ℚ) / (2 / 3) = 3 / 2 := by simp
   intro h
   apply Rat.mk_eq_false
   show 1 * 2 * 6 ≠ 3 * 6 * 2 by
     norm_num
