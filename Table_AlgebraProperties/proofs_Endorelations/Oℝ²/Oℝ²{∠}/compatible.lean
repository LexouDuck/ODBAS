
-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : Oℝ²)
-- Define the infix operator in question
local notation `○` := (∠)

-- Define the proposition
theorem {a n : Oℝ²} : ∀(n : ℕ) ∀(μ : Oℝ²ⁿ→?) (a₁ ○ a'₁) ∧ … ∧ (aₙ ○ a'ₙ) ⇒ μ(a₁…aₙ) ○ μ(a'₁…a'ₙ) :=
begin
  -- TODO:proof
end
