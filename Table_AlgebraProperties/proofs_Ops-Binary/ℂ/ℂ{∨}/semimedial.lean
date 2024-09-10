import Mathlib.Data.Complex
import Mathlib.Analysis.Complex

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℂ)
-- Define the infix operator in question
local notation `○` := (∨)

-- Define the proposition
theorem {a b c : ℂ} : (a ○ a) ○ (b ○ c) = (a ○ b) ○ (a ○ c) ∧ (b ○ c) ○ (a ○ a) = (b ○ a) ○ (c ○ a) :=
begin
  -- TODO:proof
end
