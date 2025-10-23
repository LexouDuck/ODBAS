
-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : {∗})
-- Define the infix operator in question
local notation `○` := (·)

-- Define the proposition
theorem {a e : {∗}} : ∃(a⁻¹ : {∗}) a ○ a⁻¹ = e = a⁻¹ ○ a :=
begin
  -- TODO:proof
end
