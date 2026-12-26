import Mathlib.Data.Nat.Mod
import Mathlib.Data.Int.Mod

namespace my_f_p

variables (p : ℕ) (a b : ℕ)

-- Define the type ℤ/pℤ as the residue class modulo p
def F_p_gcd {m : ℕ} : Type := ℤ/pℤ

-- Define the operation ∘ as multiplication modulo p
local notation "∘" := (*) [mod p]

lemma exists_b_or_a_of_ab (ab : ℕ) :
  ∃ (b : ℕ) (h : b = 0 ∨ a = 0), (b ∘ a) ∘ a = b ∘ (a ∘ a) [mod p] :=
begin
  -- Use the property that ab ≡ 0 [mod p] if ab is divisible by p
  have h_mod : ab % p = 0,
  { exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_lt ab) (by simp)) },

  -- By cases on whether a = 0 or b = 0
  by_cases ha : a = 0,
  { use [0, or.inr ha],
    simp only [ha, Nat.zero_mod, mul_zero, zero_mod] },
  by_cases hb : b = 0,
  { use [0, or.inl hb],
    simp only [hb, Nat.zero_mod, mul_zero, zero_mod] },

  -- If neither a nor b is zero, we need to show the condition holds.
  -- Note that `∘` is used for multiplication modul
end
