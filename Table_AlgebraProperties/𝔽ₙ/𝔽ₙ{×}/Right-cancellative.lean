import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Modeq
import Mathlib.Algebra.Group.Inverse

-- Define the property: `a` is a unit modulo `n`
def is_unit (a n : ℕ) : Prop :=
  Nat.gcd a n = 1

-- Statement of the theorem
theorem unit_mul_imp_eq {n a b c : ℕ} (h : is_unit a n) :
  (b * a % n = c * a % n) → (b % n = c % n) :=
begin
  intro h_eq,
  -- Using the fact that `a` is a unit, i.e., `gcd(a, n) = 1`, so `a` has an inverse modulo `n`
  have ha_unit : is_unit a n := h,
  have a_inv_exists : ∃ a_inv : ℕ, (a * a_inv) % n = 1,
  {
    -- Since gcd(a, n) = 1, there exists an inverse of a modulo n
    use Nat.modInv a n,
    apply Nat.mod_inv_eq_gcd,
    rw ha_unit,
  },
  cases a_inv_exists with a_inv ha_inv,

  -- Multiply both sides of the congruence by the inverse of `a`
  calc b % n = (b * a * a_inv) % n : by rw [mul_assoc, ha_inv, mul_one]
  ... = (c * a * a_inv) % n : by rw [h_eq]
  ... = c % n : by rw [mul_assoc, ha_inv, mul_one],

end
