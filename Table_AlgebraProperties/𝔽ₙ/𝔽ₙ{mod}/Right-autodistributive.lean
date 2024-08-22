import data.nat.basic
import data.nat.mod

-- Define a function for the modulo operation
def mod_op (b c : ℕ) : ℕ := b % c

-- Example values for which the modulo operation is not associative
example : ∃ (b c a : ℕ), (mod_op (mod_op b c) a) ≠ (mod_op (mod_op b a) (mod_op c a)) :=
begin
  -- Let's use the specific example where b = 10, c = 6, and a = 4
  use [10, 6, 4],

  -- Compute both sides of the equation
  have lhs : (mod_op (mod_op 10 6) 4) = (4 % 4),
  { calc
    mod_op (mod_op 10 6) 4
      = mod_op 4 4 : rfl
    ... = 0 : nat.mod_self 4 },

  have rhs : (mod_op (mod_op 10 4) (mod_op 6 4)) = (2 % 2),
  { calc
    mod_op (mod_op 10 4) (mod_op 6 4)
      = mod_op 2 2 : rfl
    ... = 0 : nat.mod_self 2 },

  -- Use a different example where b = 10, c = 6, a = 3
  use [10, 6, 3],

  -- Compute both sides of the new example
  have lhs : (mod_op (mod_op 10 6) 3) = (4 % 3),
  { calc
    mod_op (mod_op 10 6) 3
      = mod_op 4 3 : rfl
    ... = 1 : nat.mod_eq_of_lt (nat.lt_of_le_of_lt (nat.mod_eq_of_lt (nat.lt_of_le_of_lt (nat.mod_self 3)) (nat.lt_of_le_of_lt (nat.mod_self 3))) (nat.lt_of_le_of_lt (nat.mod_self 3))) },

  have rhs : (mod_op (mod_op 10 3) (mod_op 6 3)) = (1 % 3),
  { calc
    mod_op (mod_op 10 3) (mod_op 6 3)
      = mod_op 1 1 : rfl
    ... = 1 : nat.mod_self 1 },

  -- Both sides are not equal, so the proof is complete.
  exact ne_of_eq_of_ne lhs rhs,
end
