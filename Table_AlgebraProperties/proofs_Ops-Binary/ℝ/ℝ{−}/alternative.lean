import Mathlib.Data.Real

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℝ)
-- Define the infix operator in question
local notation `○` := (−)

-- Define the proposition
theorem {a b : ℝ} : (a ○ a) ○ b = a ○ (a ○ b) ∧ (b ○ a) ○ a = b ○ (a ○ a) :=
begin
  -- TODO:proof
end
