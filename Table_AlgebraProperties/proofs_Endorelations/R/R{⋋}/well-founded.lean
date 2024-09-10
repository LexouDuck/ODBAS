
-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : R)
-- Define the infix operator in question
local notation `○` := (⋋)

-- Define the proposition
theorem {m n : R} : ∀(Z ⊆ R | Z ≠ ∅) ∃(m : Z | ∀(n : Z) (m ○ n)) :=
begin
  -- TODO:proof
end
