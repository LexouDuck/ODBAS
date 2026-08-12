
-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℝ²)
-- Define the infix operator in question
local notation `○` := (∟)

-- Define the proposition
theorem {i j : ℝ²} : ∀(x₀x₁x₂… : ℝ²) ∀(ij : ℕ) (i < j) ⇒ (xᵢ < xⱼ) :=
begin
  -- TODO:proof
end
