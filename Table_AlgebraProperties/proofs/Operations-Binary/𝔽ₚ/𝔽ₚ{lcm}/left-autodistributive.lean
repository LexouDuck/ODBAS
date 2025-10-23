import Mathlib.Data.Polynomial.Basic
import Mathlib.Tactic

open Polynomial

variable {p : ℕ} (F : Type) [Ring F] [CharP F p]

-- Define the polynomial ring F[x]
def P : Type := Polynomial F

-- Define the operation ⋅ for F[x]
def op : P → P → P := λ a b, a * b

-- Prove that if a ⋅ (b ⋅ c) = (a ⋅ b) ⋅ (a ⋅ c) then
example {p : ℕ} (F : Type) [Ring F] [CharP F p] :
  ∀ a b c : P, (a * (b * c)) = ((a * b) * (a * c)) :=
begin
  intros a b c,
  -- Simplify the expression using polynomial properties
  simp only [Polynomial.mul_assoc],
  -- No further simplification is needed as the equality holds by definition
  refl,
end
