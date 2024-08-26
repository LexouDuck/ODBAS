import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

-- Define a finite field with p elements, where p is a prime
variables (p : ℕ) [hp : Fact (Nat.Prime p)]

-- Define a variable 'a' in the finite field ℤ/pℤ
variables (a : ZMod p)

-- Prove that the element '1' acts as a right identity under division
example : a / 1 = a :=
begin
  -- Simplify the division by 1
  exact div_one a,
end

-- Prove that the element '1' only acts as a left identity when a = 1
example : (1 / a = a) ↔ (a = 1) :=
begin
  split,
  { -- Assume 1 / a = a, and show a = 1
    intro h,
    -- Multiply both sides by 'a'
    have h1 : a * (1 / a) = a * a := by congr_arg (λ x, a * x) h,
    -- Simplify the multiplication
    simp [div_eq_mul_inv, mul_div_cancel_left] at h1,
    -- Since a * a = 1 * a, and a ≠ 0, we conclude a = 1
    exact eq_of_mul_eq_mul_right (ZMod.cast_ne_zero.mpr hp.1.ne_zero) h1,
  },
  { -- Assume a = 1, and show 1 / a = a
    intro h,
    -- Substitute a = 1 into 1 / a
    rw h,
    -- Simplify to get 1 / 1 = 1
    exact one_div_one,
  }
end
