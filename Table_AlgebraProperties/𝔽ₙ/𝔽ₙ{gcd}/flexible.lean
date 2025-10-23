import Mathlib.Data.Nat.Gcd.Basic

-- Define a, b as natural numbers
variables (a b : ℕ)

-- Prove the equality
example : Nat.gcd (Nat.gcd a b) a = Nat.gcd a (Nat.gcd b a) :=
begin
  -- Use the associativity and commutativity properties of gcd
  exact Nat.gcd_assoc a b a,
end
