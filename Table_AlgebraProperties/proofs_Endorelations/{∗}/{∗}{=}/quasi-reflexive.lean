
-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : {∗})
-- Define the infix operator in question
local notation `○` := (=)

-- Define the proposition
theorem {a b : {∗}} : (a ○ b) ⇒ (a ○ a) ∧ (b ○ b) :=
begin
  -- TODO:proof
end
