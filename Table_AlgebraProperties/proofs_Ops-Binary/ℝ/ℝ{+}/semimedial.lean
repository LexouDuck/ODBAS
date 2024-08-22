import Mathlib.Data.Real

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℝ)
-- Define the infix operator in question
local notation `○` := (+)

-- Define the proposition
theorem {a b c : ℝ} : (a ○ a) ○ (b ○ c) = (a ○ b) ○ (a ○ c) ∧ (b ○ c) ○ (a ○ a) = (b ○ a) ○ (c ○ a) :=
begin
  -- TODO:proof
end
