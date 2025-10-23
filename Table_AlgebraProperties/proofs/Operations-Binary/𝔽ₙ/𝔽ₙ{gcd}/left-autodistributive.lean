import Mathlib.Data.Nat.Gcd

-- Define natural numbers a, b, c
variables (a b c : ℕ)

-- Prove that gcd operation is associative
example : Nat.gcd a (Nat.gcd b c) = Nat.gcd (Nat.gcd a b) (Nat.gcd a c) :=
begin
  -- By gcd properties, both sides simplify to gcd(a, b, c)
  exact Nat.gcd_assoc a b c,
end
