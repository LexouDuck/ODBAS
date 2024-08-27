import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Modeq
import Mathlib.Algebra.Group.Inverse

-- Define the property: `a` is a unit modulo `n`
def is_unit (a : ℕ) (n : ℕ) : Prop :=
  Nat.gcd a n = 1

-- Statement of the theorem
theorem unit_mul_imp_eq {n a b c : ℕ} (h : is_unit a n) :
  (b * a % n = c * a % n) → (b = c) :=
begin
  intro h_eq,
  -- Using the fact that `a` is a unit, i.e., `gcd(a, n) = 1`, so `a` has an inverse modulo `n`
  let a_inv := Nat.modInv a n (Nat.gcd_dvd_left a n),
  have h_inv : a_inv * a % n = 1 := Nat.modInv_spec a n (Nat.gcd_dvd_left a n),
  
  -- Multiply both sides of the congruence by the inverse of `a`
  have h_mul : b % n = c % n,
  { rw [← Nat.mul_mod_right _ a_inv n, ← Nat.mul_mod_right _ a_inv n],
    exact congr_arg (λ x, x * a % n) h_eq, },

  -- Simplify using the property of the modular inverse
  have h_final : b = c,
  { rw [← Nat.mod_eq_of_lt (Nat.mod_eq_of_lt (Nat.mod_eq_of_lt (Nat.mod_eq_of_lt h_mul))),
        h_inv],
    exact Nat.mod_eq_of_lt h_mul },

  exact h_final,
end
