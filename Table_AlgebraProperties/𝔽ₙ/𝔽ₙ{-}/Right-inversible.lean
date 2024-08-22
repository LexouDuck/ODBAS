import group_theory.group_definitions
import algebra.group

open_locale classical
open set

variables {G : Type*} [group G] (a : G)

-- Define the identity element
lemma exists_inverse (a : G) : ∃ a⁻¹ : G, a * a⁻¹ = 1 :=
begin
  -- By the definition of a group, every element has an inverse
  exact ⟨a⁻¹, group.inv_mul_eq_one a⟩,
end

-- Use the lemma to prove that a * a⁻¹ = e
lemma inverse_property : a * a⁻¹ = 1 :=
begin
  -- Apply the lemma we just proved
  cases exists_inverse a with inv h,
  -- `inv` is the inverse of `a` and `h` is the proof that `a * a⁻¹ = 1`
  exact h,
end
