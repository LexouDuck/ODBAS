import Mathlib.Algebra.Field.Basic

-- Define a commutative ring with division (assuming we are in a field here)
variable {R : Type*} [Field R] -- Use `Field` for division

-- Define a proof for the property
theorem division_property (a b : R) (hb : b ≠ 0) (ha : a ≠ 0) :
  (a / b) / a = a / (b / a) :=
begin
  -- Convert division to multiplication by the inverse
  have h1 : a / b = a * b⁻¹,
  { exact div_eq_mul_inv a b },

  -- Substitute into the left side
  have h2 : (a / b) / a = (a * b⁻¹) / a,
  { exact h1 },

  -- Convert the division by `a` into multiplication by the inverse of `a`
  have h3 : (a * b⁻¹) / a = (a * b⁻¹) * a⁻¹,
  { exact div_eq_mul_inv (a * b⁻¹) a },

  -- Simplify using the properties of multiplication and the inverse
  have h4 : (a * b⁻¹) * a⁻¹ = a * (b⁻¹ * a⁻¹),
  { exact mul_assoc (a * b⁻¹) a⁻¹ a⁻¹ },

  -- Use the fact that multiplication is associative
  have h5 : a * (b⁻¹ * a⁻¹) = (a * a⁻¹) * b⁻¹,
  { exact mul_assoc a (a⁻¹ * b⁻¹) },

  -- Simplify using the property of inverses
  have h6 : a * a⁻¹ = 1,
  { exact inv_mul_cancel ha },

  -- Substitute 1 in the expression
  have h7 : (a * a⁻¹) * b⁻¹ = 1 * b⁻¹,
  { rw h6 },

  -- Simplify to get the final result
  have h8 : 1 * b⁻¹ = b⁻¹,
  { exact one_mul b⁻¹ },

  -- Show the final equality
  exact h8,
end
