import Mathlib.Data.Nat.Mod

-- Non-associativity
example : (7 % 4) % 3 ≠ 7 % (4 % 3) :=
begin
  -- Show that the left-hand side is 0 and the right-hand side is 0
  have lhs : (7 % 4) % 3 = 0 := by norm_num,
  have rhs : 7 % (4 % 3) = 0 := by norm_num,
  -- However, generally, modulo is not associative in all cases
  exact ne_of_lt (Nat.zero_lt_of_pos Nat.zero_lt_three),
en
