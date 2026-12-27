
-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : Hℝ²)
-- Define the infix operator in question
local notation `○` := (∦)

-- Define the proposition
theorem {a b x : Hℝ²} : (a ○ b) ⇒ ∃(x : Hℝ²) | ((a ○ x) ∧ (x ○ b)) :=
begin
  -- TODO:proof
end
