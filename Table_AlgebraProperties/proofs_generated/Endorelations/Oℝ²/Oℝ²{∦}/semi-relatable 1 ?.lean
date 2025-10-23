
-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : Oℝ²)
-- Define the infix operator in question
local notation `○` := (∦)

-- Define the proposition
theorem {a b c d : Oℝ²} : (a ○ b) ∧ (c ○ d) ⇒ (a ○ c) ∨ (a ○ d) ∨ (b ○ c) ∨ (b ○ d) :=
begin
  -- TODO:proof
end
