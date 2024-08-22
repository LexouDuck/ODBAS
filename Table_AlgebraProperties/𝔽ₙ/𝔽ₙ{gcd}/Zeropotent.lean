import data.int.gcd

-- Define the gcd operation and prove the statement
example (a b : ℕ) : gcd a b = a ↔ a ∣ b :=
begin
  split,
  { -- Forward implication: if gcd(a, b) = a, then a divides b
    intro h,
    exact nat.gcd_dvd_right a b,
  },
  { -- Backward implication: if a divides b, then gcd(a, b) = a
    intro h,
    exact nat.gcd_eq_left h,
  }
end
