import data.polynomial
import tactic

open polynomial

variables {p : ℕ} (F : Type) [ring F] [char_p F p]

-- Define the polynomial ring F[x]
def P : Type := F[x]

-- Define the operation ⋅ for F[x]
def op : P → P → P := λ a b, a * b

-- Prove that if a ⋅ (b ⋅ c) = (a ⋅ b) ⋅ (a ⋅ c) then
example {p : ℕ} (F : Type) [ring F] [char_p F p] :
  ∀ a b c, (a * ((b * c))) = (((a * b)) * (a * c)) :=
begin
  intros a b c,
  simp only [mul_sub, one_mul],
  refl,
end
