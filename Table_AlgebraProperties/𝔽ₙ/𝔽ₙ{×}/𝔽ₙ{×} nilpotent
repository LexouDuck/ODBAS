import algebra.group_power
import field_theory.finite

open_locale big_operators

-- Define the finite field
variables {F : Type*} [field F] [fintype F]

-- The multiplicative group of the field F is finite
instance : fintype (F × F) := fintype.of_fintype (F × F)

-- Every element has a finite order.
theorem finite_field_element_order (a : F) :
  ∃ n : ℕ, a ^ n = 1 :=
begin
  -- Since F is a finite field, its multiplicative group is also finite
  have h : ∃ n : ℕ, a ^ n = 1, from field.finite_of_finite (F × F),

  -- Apply the fact that every element of the finite group has finite order
  exact h,
end
