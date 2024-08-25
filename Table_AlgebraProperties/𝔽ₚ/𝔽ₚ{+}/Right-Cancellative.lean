import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic -- for ℤ/ℤ

variables (p : ℕ) (a b c : ℕ)

def Fp {m : ℕ} : Type := ℤ / ((p + 1) * m)

local infixl:70 " ∘ " => (· + ·) % (p + 1)

lemma exists_b_of_c (c : ℕ) :
  ∃ (b : ℕ) (h_le : b ≥ c - (p + 1) * Nat.div 2 m + 1), b + a ≡ c + a % ((p + 1) * m) :=
begin
  -- Use a specific value for b that satisfies the condition
  let b := c,
  have h_le : b ≥ c - (p + 1) * Nat.div 2 m + 1,
  { exact Nat.le_refl b },
  use [b, h_le],
  -- Simplify the congruence
  have h_mod : (b + a) % ((p + 1) * m) = (c + a) % ((p + 1) * m),
  { simp [Nat.mod_eq_of_lt, Nat.mod_eq_of_lt] },
  exact h_mod,
end
