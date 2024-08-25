import Mathlib.Algebra.Polynomial
import Mathlib.Tactic

open Polynomial

variables {p : ℕ} (F : Type) [Ring F] [CharP F p]

-- Define the polynomial ring F[x]
def P : Type := Polynomial F

-- Define the operation ⋅ for F[x]
def op : P → P → P := λ a b, a * b

-- Prove that if (b ⋅ c) ⋅ a = (b ⋅ a) ⋅ (c ⋅ a) then
example {p : ℕ} (F : Type) [Ring F] [CharP F p] :
  ∀ a b c, (op (op b c) a) = (op (op b a) (op c a)) :=
begin
  intros a b c,
  simp only [op, Polynomial.mul_assoc],
  refl,
end
