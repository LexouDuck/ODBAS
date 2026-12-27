
-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℝ²)
-- Define the infix operator in question
local notation `○` := (∟)

-- Define the proposition
theorem {a b c : ℝ²} : (b ○ a) ∧ (c ○ a) ⇒ (b ○ c) :=
begin
  -- TODO:proof
end
