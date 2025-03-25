import Mathlib.Data.Rat.Basic

 def divide (a b : ℚ) : ℚ := a / b


 example (a b : ℚ) (hb : b ≠ 0) : (divide (divide a b) b) = divide a (divide b b) := by
   simp [divide]
   field_simp
   ring

 example (a b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) : (divide (divide a b) c) = divide a (divide b c) := by
   simp [divide]
   field_simp
   ring
