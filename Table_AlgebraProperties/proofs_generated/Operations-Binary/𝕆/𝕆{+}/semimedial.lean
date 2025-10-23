
-- Define the algebraic structure in question

structure Octonion where
  e0 : ℝ -- real part
  e1 : ℝ -- imaginary part 1
  e2 : ℝ -- imaginary part 2
  e3 : ℝ -- imaginary part 3
  e4 : ℝ -- imaginary part 4
  e5 : ℝ -- imaginary part 5
  e6 : ℝ -- imaginary part 6
  e7 : ℝ -- imaginary part 7


-- Define the variables used to express the property
variables (a b c d : 𝕆)
-- Define the infix operator in question
local notation `○` := (+)

-- Define the proposition
theorem {a b c : 𝕆} : (a ○ a) ○ (b ○ c) = (a ○ b) ○ (a ○ c) ∧ (b ○ c) ○ (a ○ a) = (b ○ a) ○ (c ○ a) :=
begin
  -- TODO:proof
end
