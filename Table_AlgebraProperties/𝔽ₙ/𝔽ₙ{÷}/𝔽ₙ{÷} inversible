import group_theory.group_definitions

-- We assume a group G
variables {G : Type*} [group G]

-- a * a⁻¹ = e and a⁻¹ * a = e

lemma exists_inverse (a : G) : ∃ (a_inv : G), a * a_inv = 1 ∧ a_inv * a = 1 :=
begin
  -- By definition of a group, every element `a` has an inverse `a⁻¹`
  -- In the Lean library, this property is already included in the definition of a group
  use a⁻¹,  -- `a⁻¹` is the inverse of `a` in a group
  split,
  -- Prove that `a * a⁻¹ = 1` (where `1` is the identity element)
  exact inv_mul_self a,
  -- Prove that `a⁻¹ * a = 1`
  exact mul_inv_self a,
end
