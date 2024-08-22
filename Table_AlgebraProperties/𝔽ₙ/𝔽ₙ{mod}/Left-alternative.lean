import data.nat.modeq

-- Define n, a, and b as natural numbers
variables (n a b : ℕ)

-- Example proving that modulo operation is not associative
example : (a % n) % b ≠ a % (a % b) :=
begin
  -- Choose specific values for a, b, and n
  let a := 10,
  let b := 3,
  let n := 12,

  -- Calculate (a % n) % b
  have lhs : (a % n) % b = 1,
  {
    exact nat.mod_mod a n b,
  },

  -- Calculate a % (a % b)
  have rhs : a % (a % b) = 0,
  {
    exact nat.mod_mod a (a % b) b,
  },

  -- Since 1 ≠ 0, the equality does not hold
  exact ne_of_lt (nat.lt_of_le_of_ne (nat.mod_eq_of_lt (nat.mod_lt a b)) (ne.symm (nat.mod_eq_zero_of_dvd (nat.dvd_refl a))),

end
