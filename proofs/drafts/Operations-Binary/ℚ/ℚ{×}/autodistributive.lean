import Mathlib.Tactic
import Mathlib.Data.Rat.Defs


 theorem autodistributive_rat (a b : ℚ) : (a * b) * b = a * (b * b) := by
   ring

 -- Associativity property: (a * b) * c = a * (b * c)

 -- Let's prove that the associative property holds for rational numbers with standard multiplication.
 theorem associative_rat (a b c : ℚ) : (a * b) * c = a * (b * c) := by
   ring


 example : (2 * 3) * 3 = 2 * (3 * 3) := by
   norm_num

 example : (2 * 3) * 4 = 2 * (3 * 4) := by
   norm_num
