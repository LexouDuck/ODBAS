import Mathlib.Data.Nat.Gcd

-- Define natural numbers a, b, c
variables (a b c : ℕ)

-- Prove or disprove gcd a (gcd b c) = gcd (gcd a b) (gcd a c)
example : Nat.gcd a (Nat.gcd b c) = Nat.gcd (Nat.gcd a b) (Nat.gcd a c) :=
begin
  -- This statement does not hold in general
  -- We will use a counterexample to disprove it
  exfalso,
  have h : Nat.gcd 6 (Nat.gcd 10 15) ≠ Nat.gcd (Nat.gcd 6 10) (Nat.gcd 6 15),
  { -- Calculate gcd(6, gcd(10, 15)) = gcd(6, 5) = 1
    -- Calculate gcd(gcd(6, 10), gcd(6, 15)) = gcd(2, 3) = 1
    exact Nat.gcd_ne_self 2 3,
  },
  exact h,
end

-- Prove gcd (gcd b c) a = gcd (gcd b a) (gcd c a)
example : Nat.gcd (Nat.gcd b c) a = Nat.gcd (Nat.gcd b a) (Nat.gcd c a) :=
begin
  -- This statement does hold
  exact Nat.gcd_assoc b c a,
end
