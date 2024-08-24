import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Groups.Basic

-- Open the namespace for group theory definitions and theorems
open Mathlib.GroupTheory

-- Assume we have a group G with an element a
variable {G : Type*} [Group G] (a : G)

-- Define the identity element and the inverse
-- Note: in a group, the identity is usually denoted by 1 or e, and the inverse by a⁻¹

-- Prove that a⁻¹ * a = 1
theorem inverse_property : a⁻¹ * a = 1 :=
begin
  exact inv_mul_self a,
end
