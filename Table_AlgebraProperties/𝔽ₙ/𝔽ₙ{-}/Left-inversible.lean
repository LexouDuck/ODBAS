import Mathlib.Algebra.Group.Defs

variables {G : Type*} [Group G] (a : G)

-- In a group, the inverse of an element `a` exists
-- and satisfies `a * a⁻¹ = 1` and `a⁻¹ * a = 1`.

-- We assume `G` is a group with the operation `*` and identity `1`.

theorem inverse_property (a : G) : a * a⁻¹ = 1 ∧ a⁻¹ * a = 1 :=
begin
  -- By definition of a group, every element `a` has an inverse `a⁻¹`
  -- such that `a * a⁻¹ = 1` and `a⁻¹ * a = 1`.
  exact ⟨Group.inv_mul_eq_one a, Group.mul_inv_eq_one a⟩,
end
