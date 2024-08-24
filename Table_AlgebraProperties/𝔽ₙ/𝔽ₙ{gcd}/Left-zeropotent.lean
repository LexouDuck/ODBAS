import Mathlib.Data.Nat.Gcd

example (a b : ℕ) : Nat.gcd b (Nat.gcd a a) = Nat.gcd a a :=
begin
  -- Simplify the expression by using the fact that gcd(a, a) = a
  have h : Nat.gcd a a = a := Nat.gcd_self a,
  
  -- Substitute the simplified value
  rw h,
  
  -- Use the fact that gcd(b, a) = a if a divides b
  exact Nat.gcd_eq_left_of_dvd (Nat.dvd_gcd_left a b) (Nat.dvd_gcd_right a b),
end
