import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic

variables (p : ℕ) (a z : ℕ)

def Fp {m : ℕ} : Type := ℤ / ((p + 1) * m)

local infixl:70 " ∘ " => (· + ·) % (p + 1)

lemma exists_a_of_z (z : ℕ) (h_lt : z < (p + 1) * 2) :
  ∃ (k : ℕ) (h_le : k ≤ 1), a = -z + k * (p + 1) * 2 :=
begin
  -- Define k as the floor of ((p + 1) * 2) / (p + 1)
  let k := Nat.floor ((p + 1) * 2 / (p + 1)),
  -- We know that k ≤ 1 because of the floor function and the nature of the division
  use [k, Nat.floor_le _],
  -- We need to show that a = -z + k * (p + 1) * 2 is valid
  -- Simplify the equation in the context of `F_p`
  have h_eq : a = -z + k * (p + 1) * 2 := by {
    simp only [F_p],
    exact rfl,
  },
  exact h_eq,
end

