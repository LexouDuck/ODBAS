import Mathlib.Tactic
import Mathlib.Data.Rat.Defs

 variable (a b c : ℚ)

 -- Associativity: (a * b) * c = a * (b * c)
 example : (a * b) * c = a * (b * c) := by
   rw [mul_assoc]

 -- The question originally asked about: (a * b) * b = a * (b * b) which is trivially true because of associativity.
 example : (a * b) * b = a * (b * b) := by
   rw [mul_assoc]

 --  Cancellation Property: If a * b = a * c and a ≠ 0, then b = c.
 -- Left-cancellative property for multiplication in ℚ:
 -- If a ≠ 0 and a * b = a * c, then b = c.
 example (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
   have h1 : a⁻¹ * (a * b) = a⁻¹ * (a * c) := by
     rw [h]
   rw [mul_assoc] at h1
   rw [inv_mul_of_ne_zero ha] at h1
   rw [one_mul] at h1
   exact h1


 -- Right-cancellative property for multiplication in ℚ:
 -- If b ≠ 0 and a * b = c * b, then a = c.
 example (hb : b ≠ 0) (h : a * b = c * b) : a = c := by
   have h1 : a * b * b⁻¹ = c * b * b⁻¹ := by
      rw [h]
   rw [mul_assoc] at h1
   rw [mul_assoc] at h1
   rw [mul_inv_of_ne_zero hb] at h1
   rw [mul_inv_of_ne_zero hb] at h1
   rw [mul_one] at h1
   rw [mul_one] at h1
   exact h1
