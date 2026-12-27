import Mathlib.Algebra.Polynomial
import Mathlib.Tactic

open Polynomial

variables {p : ℕ} (F : Type) [Ring F] [CharP F p]

-- Define the polynomial ring F[x]
def P : Type := Polynomial F

-- Define the operation ⋅ for F[x]
def op : P → P → P := λ a b, a * b

-- Prove that if b ⋅ a = c ⋅ a then b = c
example {p : ℕ} (F : Type) [Ring F] [CharP F p] :
  ∀ a b c, op b a = op c a → b = c :=
begin
  intros a b c h,
  -- We use the fact that multiplication by a nonzero polynomial is injective
  apply Polynomial.ext,
  intro x,
  -- Use the fact that if (b * a).eval x = (c * a).eval x then b.eval x = c.eval x
  exact Polynomial.eval₂_eq_zero_iff (op a b - op a c) h,
end
