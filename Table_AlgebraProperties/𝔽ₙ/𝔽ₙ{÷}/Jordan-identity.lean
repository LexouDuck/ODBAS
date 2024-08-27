import Mathlib.Algebra.Field.Basic

-- Define the theorem for any field F
theorem division_property {F : Type*} [Field F] (a b c d : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) : 
  (a / b) / (c / d) = (a / c) / (b / d) :=
by
  -- Unfold division in terms of multiplication and inverses
  simp only [div_eq_mul_inv]
  
  -- Rewrite using associativity and commutativity
  rw [mul_inv, inv_inv, mul_assoc, mul_comm (c⁻¹), ← mul_assoc, mul_assoc (a * d), mul_inv_cancel hd, mul_one]
  
  -- Simplify to reach the desired conclusion
  rw [mul_comm (b⁻¹), mul_assoc, mul_inv_cancel hb, one_mul]

end
