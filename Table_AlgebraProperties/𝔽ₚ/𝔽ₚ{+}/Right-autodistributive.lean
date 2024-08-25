import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Simp

variables (p : ℕ) (a b c : ℕ)

def Fp {m : ℕ} : Type := ℤ / ((p + 1) * m)

local infixl:70 " ∘ " => (· + ·) % (p + 1)

lemma exists_a_of_b_c (b c : ℕ) :
  ∃ (a : Fp p), a = 0 ∧ (b ∘ c) ∘ a = (b ∘ a) ∘ (c ∘ a) :=
begin
  -- Introduce variables b and c
  intros b c,

  -- Use a = 0
  use 0,
  split,

  -- Prove that a = 0
  simp only [Fp],

  -- Simplify the given expression
  simp only [Fp, ← local_notation, zero_add, add_zero],
end
