import Mathlib.NumberTheory.Padics

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℚₚ)
-- Define the infix operator in question
local notation `○` := (^)

-- Define the proposition
theorem {a b c d : ℚₚ} : (a ○ b) ○ (c ○ d) = (a ○ c) ○ (b ○ d) :=
begin
  -- TODO:proof
end
