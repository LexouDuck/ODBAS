import Mathlib.Algebra.Group.Basic
import Mathlib.GroupTheory.GroupDef

-- Define a group `G` with the multiplication operation `*` and the identity element `1`
variables {G : Type*} [Group G]

-- Theorem: In a group, every element `a` has an inverse `a⁻¹` such that `a⁻¹ * a = 1`
theorem inverse_exists (a : G) : ∃ (a_inv : G), a_inv * a = 1 :=
begin
  -- Using the fact that `a` has an inverse in the group
  use a⁻¹,
  -- Applying the property of the inverse in a group
  exact Group.inv_mul_self a,
end
