import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

-- Let p be a prime number
variables {p : ℕ} [hp : Fact (Nat.Prime p)]

-- Define the finite field F_p
def F_p : Type := ZMod p

-- Define the division operation as multiplication by the inverse
instance : Div (F_p) :=
{ div := λ a b, a * b⁻¹ }

-- Prove that 1 is the unique element such that a / e = a for all a
theorem unique_identity (e : F_p) : (∀ a : F_p, a / e = a) ↔ e = 1 :=
begin
  split,
  { -- Prove that if a / e = a for all a, then e = 1
    intro h,
    have h1 : (1 / e = 1) := h 1,
    simp only [Div.div_eq_mul_inv] at h1,
    exact h1,
  },
  { -- Prove that if e = 1, then a / e = a for all a
    intro h,
    intro a,
    rw h,
    simp only [Div.div_eq_mul_inv],
  }
end
