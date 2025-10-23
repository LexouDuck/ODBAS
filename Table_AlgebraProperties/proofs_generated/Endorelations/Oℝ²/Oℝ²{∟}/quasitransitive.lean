
-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : Oℝ²)
-- Define the infix operator in question
local notation `○` := (∟)

-- Define the proposition
theorem {a b c : Oℝ²} : ((a ○ b) ∧ (b ○ c)) ∧ (¬(b ○ a) ∧ ¬(c ○ b)) ⇒ ((a ○ c) ∧ ¬(c ○ a)) :=
begin
  -- TODO:proof
end
