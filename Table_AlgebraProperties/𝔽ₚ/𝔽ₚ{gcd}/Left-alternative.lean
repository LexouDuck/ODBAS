import Mathlib.Data.Nat.Basic
import Mathlib.Data.Zmod.Basic
import Mathlib.Tactic


variables (p : ℕ) [hp : Fact (Nat.Prime p)] (a b : ℕ)

-- Define the type for the finite field ℤ/pℤ
def F_p_gcd : Type := ZMod p

-- Define the operation ∘ as multiplication modulo p
local notation "∘" := (· * ·) [mod p]

lemma exists_b_or_a_minus_one_of_aa_ab (ab : ℕ) :
  ∃ (b : F_p_gcd) (hb : b = 0 ∨ (a - 1) = 0),
    (a ∘ a) ∘ b = a ∘ (a ∘ b) :=
begin
  -- Assume that ab ≡ 0 [MOD p]
  have h: ab % p = 0,
  { rw [Nat.mod_eq_of_lt (Nat.le_of_lt (Nat.lt_of_le_and_ne (Nat.le_of_eq rfl) (ne_of_eq_of_ne rfl)))] at ab,
    exact ab },

  -- Consider cases where `a` or `b` could be zero
  by_cases ha : a = 0,
  { -- Case where `a = 0`
    use [0, Or.inl ha],
    simp [F_p_gcd, ha] },

  by_cases hb : b = 0,
  { -- Case where `b = 0`
    use [0, Or.inr rfl],
    simp [F_p_gcd, hb] },

  -- Case where `a ≠ 0` and `b ≠ 0`
  use [b, Or.inr (by simp [ha])],
  simp [F_p_gcd, *],
end
