import Mathlib.Data.Nat.Mod
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Defs

variables (p : ℕ) (a b c : ℕ)

-- Define the type ℤ/pℤ as the residue class modulo p
def F_p_gcd : Type := ZMod p

-- Define the operation ∘ as multiplication modulo p
local notation "∘" := (*) [mod p]

lemma implies_b_eq_c_of_ab_ca (h : b ∘ a = c ∘ a) : b = c :=
begin
  -- Cases where either b or c is zero
  by_cases hb : b = 0,
  { use hb,
    simp only [F_p_gcd, *] },
  by_cases hc : c = 0,
  { use hc,
    simp only [F_p_gcd, *] },

  -- If neither b nor c is zero, show b = c
  contrapose! h,
  have hbc : (b + c) % p = 0,
  { simp only [Nat.mod_eq_of_lt (le_of_eq _), ← Nat.add_mod, h], exact Nat.add_mod p _ _ },

  have hac : (a * (b + c)) % p = 0,
  { rw [mul_add, Nat.mul_mod_left, Nat.add_mod], exact Nat.add_mod p _ _ },

  have h0 : (b + c) % p = 0,
  { exact Nat.mod_eq_of_lt (Nat.add_nonneg (Nat.le_add_right _ _) (Nat.zero_le _)) },

  have h1 : a * (b + c) = a * b + a * c,
  { simp only [Nat.mul_add] },

  have h2 : (a * b + a * c) % p = 0,
  { simp only [h1, hac] },

  have h3 : (b + c) % p = 0,
  { simp only [h1, Nat.add_mod] },

  have h4 : b + c = a * b + a * c,
  { exact h2 },

  contradiction,
end
