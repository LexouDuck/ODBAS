import Mathlib.Data.Rat.Basic

 def division (a b : ℚ) : ℚ := a / b

 -- Check if (a * b) * b = a * (b * b)
 example (a b : ℚ) : (division (division a b) b) = (division a (division b b)) := by
   simp [division]
   field_simp
   rw [Rat.mul_div_mul_comm]
   simp

 -- Check if (a * b) * c = a * (b * c)
 example (a b c : ℚ) : (division (division a b) c) = (division a (division b c)) := by
   simp [division]
   field_simp
