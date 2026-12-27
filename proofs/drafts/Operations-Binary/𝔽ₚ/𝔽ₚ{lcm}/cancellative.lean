import Mathlib.Data.Polynomial
import Mathlib.Tactic

-- Open the polynomial namespace
open Polynomial

-- Define the polynomial ring F[x]
variable {p : ℕ} (F : Type*) [Ring F] [CharP F p]

-- Define the operation ⋅ for F[x]
def op : Polynomial F → Polynomial F → Polynomial F := λ a b, a * b

-- Prove that if a ⋅ b = a ⋅ c then b = c
example {p : ℕ} (F : Type*) [Ring F] [CharP F p] :
  ∀ (a b c : Polynomial F), (a * b) = (a * c) → b = c :=
begin
  intros a b c h,
  -- Using the `eq_of_mul_eq_mul_left` lemma which is available in Lean 4
  exact Polynomial.eq_of_mul_eq_mul_left h,
end
