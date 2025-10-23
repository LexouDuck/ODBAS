import Mathlib.Data.Complex
import Mathlib.Analysis.Complex

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℂ)
-- Define the infix operator in question
local notation `○` := (×)

-- Define the proposition
theorem {a z : ℂ} : ∃(z : ℂ) a ○ z = z = z ○ a :=
begin
  -- TODO:proof
end
