import Mathlib.Data.Nat.Gcd

-- Define the gcd operation on elements of the set {0, 1, ..., n-1}
def gcd_op (e a : ℕ) : ℕ := Nat.gcd e a

-- Prove that the identity element for gcd is 1
example (a n : ℕ) (h : a < n) : gcd_op 1 a = a :=
begin
  -- gcd(1, a) is always a
  exact Nat.gcd_one_right a,
end

-- Prove that 1 is the unique identity element for the gcd operation
example (e a n : ℕ) (h : a < n) (he : gcd_op e a = a) : e = 1 :=
begin
  -- The only number that satisfies gcd(e, a) = a for all a is e = 1
  have h1 : gcd_op e a = e,
  { rw [he], },
  have h2 : Nat.gcd a e = e := Nat.gcd_comm a e ▸ h1,
  exact Nat.eq_one_of_gcd_eq_left h2,
end
