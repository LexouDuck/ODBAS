
-- Define the algebraic structure in question

structure Sedenion where
  e0  : ℝ -- real part
  e1  : ℝ -- imaginary part 1
  e2  : ℝ -- imaginary part 2
  e3  : ℝ -- imaginary part 3
  e4  : ℝ -- imaginary part 4
  e5  : ℝ -- imaginary part 5
  e6  : ℝ -- imaginary part 6
  e7  : ℝ -- imaginary part 7
  e8  : ℝ -- imaginary part 8
  e9  : ℝ -- imaginary part 9
  e10 : ℝ -- imaginary part 10
  e11 : ℝ -- imaginary part 11
  e12 : ℝ -- imaginary part 12
  e13 : ℝ -- imaginary part 13
  e14 : ℝ -- imaginary part 14
  e15 : ℝ -- imaginary part 15


-- Define the variables used to express the property
variables (a b c d : 𝕊)
-- Define the infix operator in question
local notation `○` := (÷)

-- Define the proposition
theorem {a b c : 𝕊} : (a ○ a) ○ (b ○ c) = (a ○ b) ○ (a ○ c) ∧ (b ○ c) ○ (a ○ a) = (b ○ a) ○ (c ○ a) :=
begin
  -- TODO:proof
end
