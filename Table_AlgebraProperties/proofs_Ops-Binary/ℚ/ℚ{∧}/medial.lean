import Mathlib.Data.Rat

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℚ)
-- Define the infix operator in question
local notation `○` := (∧)

-- Define the proposition
theorem {a b c d : ℚ} : (a ○ b) ○ (c ○ d) = (a ○ c) ○ (b ○ d) :=
begin
  -- TODO:proof
end
