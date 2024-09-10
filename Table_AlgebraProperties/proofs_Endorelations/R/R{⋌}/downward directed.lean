
-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : R)
-- Define the infix operator in question
local notation `○` := (⋌)

-- Define the proposition
theorem {a b x : R} : ∃(x : R) | x ○ a ∧ x ○ b :=
begin
  -- TODO:proof
end
