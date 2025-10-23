import Mathlib.Data.Complex
import Mathlib.Analysis.Complex

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℂ)
-- Define the infix operator in question
local notation `○` := (∧)

-- Define the proposition
theorem {a b : ℂ} : a ○ b = b⁻¹ ○ a ∧ a ○ b = b ○ a⁻¹ :=
begin
  -- TODO:proof
end
