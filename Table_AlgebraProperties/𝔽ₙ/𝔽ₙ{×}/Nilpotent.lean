import Mathlib.Algebra.GroupPower.Basic
import Mathlib.FieldTheory.Finite

open Mathlib

-- Define the finite field
variables {F : Type*} [Field F] [Fintype F]

-- The multiplicative group of the field F is finite
instance : Fintype (F × F) := Fintype.ofFintype (F × F)

-- Every element has a finite order
theorem finite_field_element_order (a : F) :
  ∃ n : ℕ, a ^ n = 1 :=
begin
  -- Since F is a finite field, its multiplicative group is also finite
  have h : ∃ n : ℕ, a ^ n = 1 := Fintype.exists_pow_eq_one a,

  -- Apply the fact that every element of the finite group has finite order
  exact h,
end
