import Mathlib.Data.Rat.Basic

 -- The left-auto distributive property is (a * b) * b = a * (b * b)
 -- for all a, b ∈ ℚ. 

 theorem left_auto_distributive_rat (a b : ℚ) : (a * b) * b = a * (b * b) := by
   calc
     (a * b) * b = a * (b * b) := mul_assoc a b b


 -- Now, let's consider the more general left-autodistributive property:
 -- (a * b) * c = a * (b * c) for all a, b, c ∈ ℚ.
 -- This is simply the associative property of multiplication.

 theorem associative_rat (a b c : ℚ) : (a * b) * c = a * (b * c) := by
   exact mul_assoc a b c
