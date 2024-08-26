import algebra.field

-- Define a commutative ring with division (assuming we are in a field here)
variable {R : Type*} [Field R] -- Use `Field` for division

-- Define a proof for the property
theorem division_property (a b : R) (hb : b ≠ 0) (ha : a ≠ 0) :
  (a / b) / a = a / (b / a) :=
begin
  -- Convert division to multiplication by the inverse
  have h1 : a / b = a * b⁻¹,
  { simp only [div_eq_mul_inv] },

  -- Apply division by a
  have h2 : (a / b) / a = (a * b⁻¹) / a,
  { simp only [div_eq_mul_inv] },

  -- Apply division by a again
  have h3 : (a * b⁻¹) / a = (a * b⁻¹) * a⁻¹,
  { simp only [div_eq_mul_inv] },

  -- Simplify using properties of multiplication and inverse
  have h4 : (a * b⁻¹) * a⁻¹ = (a * a⁻¹) * b⁻¹,
  { simp only [mul_assoc] },

  -- Simplify further using the property of inverses
  have h5 : a * a⁻¹ = 1,
  { exact inv_mul_cancel ha },

  -- Substitute 1 in the expression
  have h6 : (a * a⁻¹) * b⁻¹ = 1 * b⁻¹,
  { rw h5 },

  -- Simplify to get the final result
  have h7 : 1 * b⁻¹ = b⁻¹,
  { simp only [one_mul] },

  -- Show the final equality
  exact h7,
end
