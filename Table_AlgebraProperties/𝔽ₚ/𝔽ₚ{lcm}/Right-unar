import data.polynomial
import tactic

open polynomial

variables {p : ℕ} (F : Type) [ring F] [char_p F p]

-- Define the polynomial ring F[x]
def P : Type := F[x]

-- Define the operation ⋅ for F[x]
def op : P → P → P := λ a b, a * b

-- Prove that if b ⋅ a = c ⋅ a then b = c
example {p : ℕ} (F : Type) [ring F] [char_p F p] :
  ∀ a b c, (b * a) = (c * a) → b = c :=
begin
  intros a b c,
  intro h,
  simp only [mul_sub, one_mul],
  refl,
end
