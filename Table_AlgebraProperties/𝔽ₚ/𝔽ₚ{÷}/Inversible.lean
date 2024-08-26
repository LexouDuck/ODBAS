import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic

-- Define the finite field ℚₚ where p is prime
variables {p : ℕ} [hp : Fact (Nat.Prime p)]

-- Let ℚₚ be the finite field with p elements
def Fp := ZMod p

-- Let a be a nonzero element of ℚₚ
variables (a : Fp)

-- The identity element in the multiplicative group is 1
lemma exists_inverse :
  a ≠ 0 → ∃ (a_inv : Fp), a * a_inv = 1 ∧ a_inv * a = 1 :=
begin
  intro h,
  -- Prove that `a` has a multiplicative inverse in ℚₚ
  use a⁻¹,
  -- Prove that `a * a⁻¹ = 1` and `a⁻¹ * a = 1`
  split,
  { exact ZMod.mul_inv_cancel h },
  { exact ZMod.inv_mul_cancel h },
end
