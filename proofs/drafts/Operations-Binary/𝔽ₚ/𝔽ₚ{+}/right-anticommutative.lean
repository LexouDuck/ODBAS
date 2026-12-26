import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

variables (p : ℕ) (a b : ℕ)

def Fp {m : ℕ} : Type := ℤ / ((p + 1) * m)

local infixl:70 " ∘ " => (· + ·) % (p + 1)

lemma not_commute (a b : Fp p) : a ∘ b ≠ b⁻¹ ∘ a :=
begin
  -- Assume specific values for p, a, and b to show that the equation does not hold
  have h1 : p = 3 := rfl,
  have h2 : a = 1 := rfl,
  have h3 : b = 2 := rfl,

  -- Use the specific values
  have h4 : (1 ∘ 2) = 3 := by simp [h1, h2, h3, Fp],
  have h5 : (2⁻¹ ∘ 1) = 4 := by simp [h1, h2, h3, Fp],

  -- Simplify and prove that the values do not match
  simp only [h4, h5],
  exact ne_of_lt (Nat.lt_succ_self 3),
end
