
-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : Hℝ²)
-- Define the infix operator in question
local notation `○` := (∟)

-- Define the proposition
theorem {a b : Hℝ²} : (a ≠ b) ⇒ (a ○ b) ∨ (b ○ a) :=
begin
  -- TODO:proof
end
