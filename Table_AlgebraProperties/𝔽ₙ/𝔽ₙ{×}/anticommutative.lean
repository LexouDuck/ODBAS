import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Units

-- Define a group
variables {G : Type*} [Group G]

-- Define the property to prove
theorem group_operation_inverse (a b : G) : a * b = b⁻¹ * a :=
begin
  -- Use the group properties to prove this theorem
  -- Start by manipulating both sides of the equation
  -- Multiply both sides by b on the right and a on the left
  have h1 : a * b * b⁻¹ = b⁻¹ * a * b * b⁻¹,
  { rw [mul_assoc, mul_left_inv, one_mul, mul_assoc, mul_left_inv, one_mul] },
  
  -- By simplifying, we get
  -- a * (b * b⁻¹) = (b⁻¹ * b) * a
  have h2 : a * 1 = 1 * a,
  { rw [mul_one, one_mul] },
  
  -- Therefore,
  exact h2,
end
