import data.nat.gcd -- Import GCD operations

example (a b : ℕ) : gcd b (gcd a a) = gcd a a :=
begin
  -- This simplifies to showing that gcd(b, a) = a if a divides b
  have h : gcd a a = a := nat.gcd_self a,
  rw h,
  exact nat.gcd_e
