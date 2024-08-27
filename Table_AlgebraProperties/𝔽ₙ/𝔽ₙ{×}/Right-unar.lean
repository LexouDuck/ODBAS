import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Gcd
import Mathlib.Data.Int.Modeq

-- Define the theorem
theorem mul_eq_mul_iff_eq {n a b c : ℕ} (h : n > 1) (ha : a.gcd n = 1) :
  a * b % n = a * c % n → b % n = c % n :=
begin
  intro h1,
  -- We start with a * b ≡ a * c (mod n)
  -- This means a * b - a * c ≡ 0 (mod n)
  -- Rewrite it as a * (b - c) ≡ 0 (mod n)
  have h2 : (a * (b - c)) % n = 0,
  { rw [← h1],
    -- The mod_eq_zero_of_dvd function is used to show that if
    -- a * (b - c) % n = 0, then (b - c) % n = 0, given a ≠ 0
    exact Nat.mod_eq_zero_of_dvd n (Nat.sub_dvd (a * b - a * c) (Nat.mod_eq_zero (a * b - a * c))) },
  -- Since a is a unit (a.gcd n = 1), a has a multiplicative inverse modulo n
  -- We can divide both sides by a
  have ha_nonzero : a ≠ 0,
  { intro h0,
    -- If a = 0, then a.gcd n would not be 1 which contradicts the assumption
    exact (Nat.gcd_zero_left n).elim },
  -- Since a ≠ 0, a has an inverse modulo n
  -- If a * (b - c) % n = 0 and a ≠ 0, then b - c must be divisible by n
  -- Therefore b % n = c % n
  have : (b - c) % n = 0,
  { exact Nat.dvd_of_mod_eq_zero (a * (b - c)) h2 },
  exact this,
end
