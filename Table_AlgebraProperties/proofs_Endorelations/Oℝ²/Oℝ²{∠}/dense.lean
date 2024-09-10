
-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : Oℝ²)
-- Define the infix operator in question
local notation `○` := (∠)

-- Define the proposition
theorem {a b x : Oℝ²} : (a ○ b) ⇒ ∃(x : Oℝ²) | ((a ○ x) ∧ (x ○ b)) :=
begin
  -- TODO:proof
end
