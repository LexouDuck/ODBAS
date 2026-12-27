import Mathlib.Data.Real

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℝ)
-- Define the infix operator in question
local notation `○` := (×)

-- Define the proposition
theorem {a b : ℝ} : a ○ b = b⁻¹ ○ a ∧ a ○ b = b ○ a⁻¹ :=
begin
  -- TODO:proof
end
