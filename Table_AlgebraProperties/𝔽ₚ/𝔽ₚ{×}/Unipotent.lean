import Mathlib.Algebra.Field
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

variables (p : ℕ) [hp : Fact (Nat.Prime p)]

-- Define the field Fp
def Fp : Type := ZMod p

-- Theorem stating that if a^2 = b^2, then a = b or a = -b
theorem squares_eq {a b : Fp p} (h : a^2 = b^2) : a = b ∨ a = -b :=
begin
  -- Rewrite the equation a^2 = b^2 as (a - b)(a + b) = 0
  have h' : (a - b) * (a + b) = 0,
  { exact h },

  -- Since Fp is a field, if the product is zero, one of the factors must be zero
  cases eq_zero_or_eq_zero_of_mul_eq_zero h' with h1 h2,

  -- Case 1: a - b = 0
  { exact Or.inl h1 },

  -- Case 2: a + b = 0
  { exact Or.inr h2 },
end
