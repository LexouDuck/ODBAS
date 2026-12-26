import Mathlib.Data.Nat.Mod

-- Define the modulo operation
example (a b n : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) : (a % a) = (b % b) :=
begin
  -- Since a % a = 0 for any non-zero a and b % b = 0 for any non-zero b, this is always true
  simp,
end
