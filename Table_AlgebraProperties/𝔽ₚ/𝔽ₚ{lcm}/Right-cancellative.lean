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
  ∀ a b c, (op b a) = (op c a) → b = c :=
begin
  intros a b c h,
  -- Use the fact that multiplication by a nonzero element is injective
  apply Polynomial.ext,
  -- Prove it by showing the coefficients are equal
  intro x,
  exact Polynomial.coeff_inj (Polynomial.eval₂_eq_zero_iff (op a b - op a c) h),
end
