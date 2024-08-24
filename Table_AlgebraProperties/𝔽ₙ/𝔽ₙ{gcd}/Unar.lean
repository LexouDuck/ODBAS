import Mathlib.Data.Nat.Gcd

-- Define a, b, c as natural numbers
variables (a b c : ℕ)

-- Prove that if gcd(a, b) = gcd(a, c), then gcd(b, a) = gcd(c, a)
example (h : Nat.gcd a b = Nat.gcd a c) : Nat.gcd b a = Nat.gcd c a :=
begin
  -- Use symmetry of gcd to conclude the proof
  rw [Nat.gcd_comm b a, Nat.gcd_comm c a],
  exact h,
end
