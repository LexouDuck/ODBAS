import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

-- Let `p` be a prime number
variables {p : ℕ} [hp : Fact (Nat.Prime p)]

-- Define the finite field `𝔽_p`
def F_p : Type := ZMod p

-- Define the division operation as multiplication by the inverse
instance : Div (F_p) :=
{ div := λ a b, a * b⁻¹ }

-- Prove that 1 is the unique element such that `a / e = a` for all `a`
theorem unique_identity (e : F_p) : (∀ a : F_p, a / e = a) ↔ e = 1 :=
begin
  split,
  { -- Prove that if `a / e = a` for all `a`, then `e = 1`
    intro h,
    -- Consider `a = 1` to get `1 / e = 1`
    have h1 : (1 / e = 1) := h 1,
    -- Simplify using the definition of division
    simp only [Div.div_eq_mul_inv] at h1,
    -- Show that `e` must be `1`
    exact eq_of_mul_eq_one_right (ne_of_gt (lt_of_le_of_ne (le_of_eq h1) (ne.symm (ZMod.inv_mul_cancel (one_ne_zero : (1 : F_p) ≠ 0))))),
  },
  { -- Prove that if `e = 1`, then `a / e = a` for all `a`
    intro h,
    intro a,
    -- Simplify using the fact that `e = 1`
    rw h,
    simp only [Div.div_eq_mul_inv],
  },
end
