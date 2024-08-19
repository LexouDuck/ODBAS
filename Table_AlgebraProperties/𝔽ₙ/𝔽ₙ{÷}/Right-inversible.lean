import algebra.field
import data.fintype.basic

-- Let's define the finite field and prove the existence of inverses for non-zero elements.

open_locale classical

-- We start by stating that we are in a finite field.
variables {F : Type*} [field F] [fintype F]

-- Define the theorem: in a finite field, every nonzero element has a multiplicative inverse.
theorem exists_inverse {a : F} (ha : a ≠ 0) : ∃ a⁻¹ : F, a * a⁻¹ = 1 :=
begin
  -- In a field, every non-zero element has an inverse.
  -- This fact is guaranteed by the field axioms.https://github.com/LexouDuck/Mathematics/tree/master/Table_AlgebraProperties/𝔽ₙ/𝔽ₙ%7B÷%7D
  exact ⟨a⁻¹, mul_inv_cancel ha⟩,
end
