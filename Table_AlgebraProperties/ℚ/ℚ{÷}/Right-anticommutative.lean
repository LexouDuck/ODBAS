import Mathlib.Data.Rat.Basic

 def div (a b : ℚ) : ℚ := a / b

 -- (a / b) / b = a / (b / b) holds when b = 1 or b = -1
 example (a : ℚ) : (div (div a 1) 1 = div a (div 1 1)) := by simp [div]
 example (a : ℚ) : (div (div a (-1)) (-1) = div a (div (-1) (-1))) := by simp [div]

 --(a / b) / c = a / (b / c) holds when a = 0

 example (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0): (div (div 0 b) c = div 0 (div b c)) := by
   simp [div]
   field_simp
   ring

 -- (a / b) / c = a / (b / c) holds when c = 1 or c = -1

 example (a b : ℚ) (hb : b ≠ 0)(ha : a ≠ 0) : (div (div a b) 1 = div a (div b 1)) := by
   simp [div]
   field_simp
   ring

 example (a b : ℚ) (hb : b ≠ 0) (ha : a ≠ 0): (div (div a b) (-1) = div a (div b (-1))) := by
   simp [div]
   field_simp
   ring
