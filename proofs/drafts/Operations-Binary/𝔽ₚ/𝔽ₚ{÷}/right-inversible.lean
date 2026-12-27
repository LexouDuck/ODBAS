import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Int.Basic

-- Define the fact that in a finite field, every non-zero element has a multiplicative inverse
theorem field_inverse_exists {p : ℕ} [hp : Fact (Nat.Prime p)] :
  ∀ (a : ZMod p) (h : a ≠ 0), ∃ b : ZMod p, a * b = 1 :=
begin
  -- Use the fact that ZMod p is a field if p is prime
  exact ZMod.exists_inv h,
end

-- Define and prove that in a finite field ZMod p, the inverse of an element exists and satisfies the identity
theorem field_inverse_correct {p : ℕ} [hp : Fact (Nat.Prime p)] (a : ZMod p) (h : a ≠ 0) :
  ∃ (a_inv : ZMod p), a * a_inv = 1 :=
begin
  -- Use the previously defined theorem to find the inverse
  exact field_inverse_exists a h,
end
