import Mathlib.Algebra.GcdMonoid
import Mathlib.Data.Int.Modeq

-- Assume `n` is a positive integer
variable {n : ℕ} [hp : Fact (n > 1)]

-- Define the multiplicative group of units modulo `n`
def units_mod (n : ℕ) : Type := {a : ℕ // a < n ∧ gcd a n = 1}

-- Define multiplication of units modulo `n`
instance : Mul (units_mod n) :=
{ mul := λ a b, ⟨(a.val * b.val) % n, 
                 Nat.mod_lt _ (Nat.pos_of_gt hp.1), 
                 by {
                   have h1 : gcd (a.val * b.val) n = 1,
                   { -- Here you would need to show that gcd of product is 1 using the properties of gcd
                     exact gcd_mul_right (a.val * b.val) n (a.prop.2) (b.prop.2) },
                   exact h1
                 }⟩ }

-- Show that if `a * b ≡ a * c` then `b ≡ c` when `a` is a unit
theorem mul_eq_mul_iff_eq (a b c : units_mod n) (h : a.val * b.val % n = a.val * c.val % n) : b.val % n = c.val % n :=
begin
  -- Here `a.val` is a unit and hence not zero modulo `n`
  have ha_nonzero : a.val ≠ 0 := by { intro h1, exact (Nat.gcd_zero_left n).elim },
  -- Use the fact that `a.val` is a unit to divide both sides by `a.val` modulo `n`
  have h_eq : b.val % n = c.val % n,
  { -- Here we use the fact that if `a` is non-zero then we can cancel `a` from both sides
    exact Nat.eq_of_mul_eq_mul_left ha_nonzero h },
  exact h_eq
end
