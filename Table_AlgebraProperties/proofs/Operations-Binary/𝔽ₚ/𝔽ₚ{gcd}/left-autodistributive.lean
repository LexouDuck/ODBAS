import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic

variables (p : ℕ) [hp : Fact (Nat.Prime p)] (a b c : ℕ)

-- Define the type F_p_gcd as ZMod p
def F_p_gcd : Type := ZMod p

-- Define the notation for multiplication modulo p
local notation "∘" := (· * ·) [mod p]

-- Prove the lemma that there exists a value for a such that the given equation holds
lemma exists_a_or_bca_a_of_abac (abc : ℕ) :
  ∃ (h : a = 0 ∨ (b * c - a * c) * a ≡ 0 [mod p]), 
  a ∘ (b ∘ c) = (a ∘ b) ∘ (a ∘ c) [mod p] :=
begin
  intros,

  -- We need to prove that there exists a value for `a` such that the equation holds
  -- and handle the case where `a = 0` or `(b * c - a * c) * a ≡ 0 [mod p]`
  by_cases ha : a = 0,
  { use [Or.inl ha],
    simp [F_p_gcd] },

  -- If `a ≠ 0`, then `a = 0` is not a valid option. We need to handle the alternative case.
  have h_mod : abc % p = 0,
  { rw [← Nat.mod_eq_of_lt (Nat.le_of_eq rfl), ← abc], simp },

  -- We need to use the case when `a ≠ 0` and `(b * c - a * c) * a ≡ 0 [mod p]`
  use [Or.inr h_mod],
  -- Simplify the equation with the given assumptions
  simp [F_p_gcd, *]
end
