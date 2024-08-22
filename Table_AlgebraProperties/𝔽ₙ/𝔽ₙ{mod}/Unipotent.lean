import data.zmod.basic

-- Define F_n as the finite field with n elements
def F_n := ℕ

-- Define the modulo operation
example (a b n : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) : (a % a) = (b % b) :=
begin
  -- Since a % a = 0 for any non-zero a, this is always true
  simp,
end
