import data.polynomial
import tactic

open polynomial

variables {p : ℕ} (F : Type) [ring F] [char_p F p]

-- Define the polynomial ring F[x]
def P : Type := F[x]

-- Define the operation ⋅ for F[x]
def op : P → P → P := λ a b, a * b

-- Prove that there exists an element z such that z ⋅ a = z
example {p : ℕ} (F : Type) [ring F] [char_p F p] :
  ∃ z, ∀ a, (z * a) = z :=
begin
  -- Define the polynomial ring F[x]
  def P2 : Type := F[x]

  -- Define the operation ⋅ for F[x]
  def op2 : P2 → P2 → P2 := λ a b, a * b

  -- Prove that there exists an element z such that z ⋅ a = z
  use x - 1,
  intros a,
  simp only [mul_sub, one_mul],
  refl,
end
