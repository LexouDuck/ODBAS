import algebra.group.basic

-- Define a group `G` with the multiplication operation `*` and the identity element `e`
variables {G : Type*} [group G]

-- Theorem: In a group, every element `a` has an inverse `a⁻¹` such that `a⁻¹ * a = e`
theorem inverse_exists (a : G) : ∃ (a_inv : G), a_inv * a = 1 :=
begin
  -- Using the fact that `a` has an inverse in the group
  use a⁻¹,
  -- Applying the property of the inverse in a group
  exact inv_mul_self a,
end
