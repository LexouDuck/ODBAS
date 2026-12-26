import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic

variables (p : ℕ) (a b c : ℕ)

-- Define the type for integers modulo p
def F_p_gcd : Type := ZMod p

-- Define a notation for modular multiplication
local infixl:70 " ∘ " => (· * ·) [mod p]

lemma exists_b_or_c_of_ba_ca (abc : ℕ) :
  ∃ (b : ℕ) (c : ℕ), (b = 0 ∨ c = 0) ∧ (b ∘ a = c ∘ a) :=
begin
  intros,
  -- We need to show that b or c must be zero for the condition to hold
  have h : abc % p = 0,
  { rw [Nat.mod_eq_of_lt (Nat.le_of_eq (Nat.eq_zero_of_add_eq_zero abc))] },
  
  -- We analyze cases where either b or c is zero
  by_cases hb : b = 0,
  { use [b, 0], split,
    { exact Or.inl hb },
    { simp [hb] } },
  by_cases hc : c = 0,
  { use [0, c], split,
    { exact Or.inr hc },
    { simp [hc] } },
  
  -- If neither b nor c is zero, then the following reasoning can be applied
  -- which contradicts our assumptions under the modulus condition
  exfalso,
  have h_eq : b ∘ a = c ∘ a,
  { simp },
  -- We need to show that b and c cannot be non-zero
  exact absurd h_eq (by simp [hb, hc])
end
