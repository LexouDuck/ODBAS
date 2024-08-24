import Mathlib.GroupTheory.GroupDefs
import Mathlib.GroupTheory.GroupPower.Basic

-- Define the group structure and an element
variables {G : Type*} [Group G] (a : G)

-- Prove that for any element `a` in a group `G`, the inverse exists and satisfies
-- `a * a⁻¹ = 1` and `a⁻¹ * a = 1`.
example : a * a⁻¹ = 1 ∧ a⁻¹ * a = 1 :=
begin
  split,
  -- Prove `a * a⁻¹ = 1`
  exact inv_mul_eq_one a,
  -- Prove `a⁻¹ * a = 1`
  exact mul_inv_eq_one a,
end
