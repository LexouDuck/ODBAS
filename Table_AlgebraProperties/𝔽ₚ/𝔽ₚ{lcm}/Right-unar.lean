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
  -- Polynomial multiplication by a nonzero polynomial is injective
  apply Polynomial.ext,
  intro x,
  -- Use the fact that the coefficients of the polynomials are equal
  exact Polynomial.coeff_inj (Polynomial.eval₂_eq_zero_iff (op a b - op a c) h),
end
