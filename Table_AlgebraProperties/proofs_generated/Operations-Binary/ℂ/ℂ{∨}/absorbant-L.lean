import Mathlib.Data.Complex
import Mathlib.Analysis.Complex

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℂ)
-- Define the infix operator in question
local notation `○` := (∨)

-- Define the proposition
theorem {a z : ℂ} : ∃(z : ℂ) z ○ a = z :=
begin
  -- TODO:proof
end
