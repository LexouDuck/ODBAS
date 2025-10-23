import Mathlib.Data.Int.ModBasic
import Mathlib.Data.Nat.Mod


variables (p : ℕ) (a : ℕ)

-- Define the type ℤ/pℤ as the residue class modulo p
def F_p_gcd {m : ℕ} : Type := Int.Mod p

-- Define the operation ∘ as multiplication modulo p
local notation "∘" := (*) [mod p]

-- Prove the existence of an inverse modulo p
lemma exists_inv_mod_p (a : ℕ) :
  ∃ (z : F_p_gcd p), a ∘ z = z [mod p] :=
begin
  -- Find the multiplicative inverse of a modulo p
  -- We need to ensure that a and p are compatible for this operation
  have h : a ≠ 0 := Nat.pos_of_ne_zero (by simp),  -- Ensure a is non-zero for inverse to exist
  use a⁻¹,  -- Use the multiplicative inverse of a in ℤ/pℤ
  simp only [F_p_gcd, Int.Mod, Nat.Mod, Int.mod_eq_of_lt],  -- Simplify the expression
  -- In Lean 4, we use the properties of `Int.Mod` and modular arithmetic
  exact Int.mod_eq_zero_of_dvd (dvd_of_mod_eq_zero (Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne h zero_le_nat)) (by simp)),
end
