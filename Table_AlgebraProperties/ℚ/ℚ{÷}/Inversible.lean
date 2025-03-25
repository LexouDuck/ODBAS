import Mathlib.Data.Rat.Basic

 
 def rat_div (x y : ℚ) : ℚ := x / y

 example : (1 : ℚ) / 2 / 3 ≠ 1 / (2 / 3) := by
   have : (1 : ℚ) / 2 / 3 = 1 / 6 := by simp
   have : (1 : ℚ) / (2 / 3) = 3 / 2 := by simp
   intro h
   apply Rat.mk_eq_false
   show 1 * 2 * 6 ≠ 3 * 6 * 2 by
     norm_num
