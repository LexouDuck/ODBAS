import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic

variables (p : ℕ) (a b c : ℕ)

def Fp (m : ℕ) : Type := ℤ / ((p + 1) * m) % ℤ

local infixl:70 " ∘ " := (fun x y => (x + y) % ((p + 1)))

lemma exists_b_of_c (c : ℕ) (m : ℕ) :
  ∃ (b : ℕ) (h : b ≤ c + (p + 1) * Nat.div 2 m - 1), (b + a) % ((p + 1) * m) = (c + a) % ((p + 1) * m) :=
begin
  use (c + (p + 1) * Nat.div 2 m - 1),
  use Nat.le_refl _,
  simp only [Fp, Nat.mod_eq_of_lt (Nat.le_add_right _ _), Nat.mod_eq_of_lt (Nat.le_add_right _ _)],
  ring,
end
