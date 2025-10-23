import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic

variables (p : ℕ) (a : ℕ)

def Fp {m : ℕ} : Type := ℤ / ((p + 1) * m)

local infixl:70 " ∘ " => (· + ·) % (p + 1)

lemma exists_b_of_a :
  ∃ (b : Fp p) (h : b = 0), (b ∘ a) ∘ a = b ∘ (a ∘ a) :=
begin
  -- Use `0` as the candidate for `b` and prove that this works
  use [0, rfl],
  -- Simplify both sides of the equation
  simp only [Fp, local infixl, mod_add_left],
  -- Since `b` is `0`, the left side and the right side are both `0`
  simp only [zero_add, add_zero],
end
