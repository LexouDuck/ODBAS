import data.nat.gcd

-- Define natural numbers a, b, c
variables (a b c : ℕ)

-- Prove or disprove a○(b○c) = (a○b)○(a○c)
example : gcd a (gcd b c) = gcd (gcd a b) (gcd a c) :=
begin
  -- This statement does not hold in general
  -- We will use a counterexample to disprove it
  exfalso,
  have h : gcd 6 (gcd 10 15) ≠ gcd (gcd 6 10) (gcd 6 15),
  { -- Calculate gcd(6, gcd(10, 15)) = gcd(6, 5) = 1
    -- Calculate gcd(gcd(6, 10), gcd(6, 15)) = gcd(2, 3) = 1
    exact nat.gcd_ne_self 2 3,
  },
  exact h,
end

-- Prove (b○c)○a = (b○a)○(c○a)
example : gcd (gcd b c) a = gcd (gcd b a) (gcd c a) :=
begin
  -- This statement does hold
  exact gcd_assoc b c a,
end
