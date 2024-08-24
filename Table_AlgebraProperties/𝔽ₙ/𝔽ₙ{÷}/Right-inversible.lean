import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Basic

-- Open the classical logic locale for classical reasoning
open_locale Classical

-- Define the finite field and prove the existence of inverses for non-zero elements
variables {F : Type*} [Field F] [Fintype F]

-- Theorem: In a finite field, every non-zero element has a multiplicative inverse.
theorem exists_inverse {a : F} (ha : a ≠ 0) : ∃ a_inv : F, a * a_inv = 1 :=
begin
  -- In a field, every non-zero element has an inverse.
  -- This fact is guaranteed by the field axioms.
  exact ⟨a⁻¹, mul_inv_cancel ha⟩,
end
