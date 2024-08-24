import Mathlib.GroupTheory.GroupBasic
import Mathlib.Algebra.Group.Defs

open Classical
open Set

variables {G : Type*} [Group G] (a : G)

-- Define the identity element
lemma exists_inverse (a : G) : ∃ (a_inv : G), a * a_inv = 1 :=
begin
  -- By the definition of a group, every element has an inverse
  exact ⟨a⁻¹, Group.inv_mul_eq_one a⟩,
end

-- Use the lemma to prove that a * a⁻¹ = e
lemma inverse_property : a * a⁻¹ = 1 :=
begin
  -- Apply the lemma we just proved
  cases exists_inverse a with inv h,
  -- `inv` is the inverse of `a` and `h` is the proof that `a * a⁻¹ = 1`
  exact h,
end
