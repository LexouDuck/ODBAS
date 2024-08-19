import group_theory.group_action
import group_theory.groups

-- Open the namespace for group theory definitions and theorems
open group_theory

-- Assume we have a group G with an element a
variables {G : Type*} [group G] (a : G)

-- Define the identity element and the inverse
-- Note: in a group, the identity is usually denoted by 1 or e, and the inverse by a⁻¹

-- Prove that a⁻¹ * a = e
theorem inverse_property (a : G) : (a⁻¹ * a) = 1 :=
begin
 
  exact inv_mul_self a,
end
