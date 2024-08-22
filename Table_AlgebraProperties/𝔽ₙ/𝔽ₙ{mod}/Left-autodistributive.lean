import data.nat.basic

-- Define modulo n addition operation
def mod_add (a b n : ℕ) : ℕ := (a + b) % n

-- Prove that the modulo addition operation is not associative in general
example (a b c n : ℕ) : mod_add a (mod_add b c n) n ≠ mod_add (mod_add a b n) (mod_add a c n) n :=
begin
  -- Calculate left-hand side
  have lhs := mod_add a (mod_add b c n) n,
  -- Calculate right-hand side
  have rhs := mod_add (mod_add a b n) (mod_add a c n) n,
  -- Example values to show inequality
  let example_a := 1,
  let example_b := 2,
  let example_c := 3,
  let example_n := 5,
  -- Substituting values
  show mod_add example_a (mod_add example_b example_c example_n) example_n ≠ mod_add (mod_add example_a example_b example_n) (mod_add example_a example_c example_n) example_n,
  simp [mod_add],
  norm_num,
end
