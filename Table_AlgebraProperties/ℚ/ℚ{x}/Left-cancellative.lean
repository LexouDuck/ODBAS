import Mathlib.Data.Rat.Basic

 variable (a b c : ℚ)

 -- Associativity: (a * b) * c = a * (b * c)
 example : (a * b) * c = a * (b * c) := by
   rw [mul_assoc]


 -- Thus, if we can show a * b = a * c implies b = c, it also means
 -- a * (b * c) = (a * b) * c

 -- Left-cancellative property for multiplication in ℚ:
 -- If a ≠ 0 and a * b = a * c, then b = c.
 example (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
   have h1 : a⁻¹ * (a * b) = a⁻¹ * (a * c) := by
     rw [h]
   rw [mul_assoc] at h1
   rw [mul_assoc] at h1
   rw [inv_mul_of_ne_zero ha] at h1
   rw [inv_mul_of_ne_zero ha] at h1
   rw [one_mul] at h1
   rw [one_mul] at h1
   exact h1

 -- (a * b) * b = a * (b * b) which is trivially true because of associativity.
 example : (a * b) * b = a * (b * b) := by
   rw [mul_assoc]

