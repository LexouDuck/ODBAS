import Mathlib.Data.Nat.Gcd

-- Define the gcd operation and prove the statement
example (a b : ℕ) : Nat.gcd a b = a ↔ a ∣ b :=
begin
  split,
  { -- Forward implication: if gcd(a, b) = a, then a divides b
    intro h,
    exact Nat.gcd_dvd_right a b,
  },
  { -- Backward implication: if a divides b, then gcd(a, b) = a
    intro h,
    exact Nat.gcd_eq_left h,
  }
end
