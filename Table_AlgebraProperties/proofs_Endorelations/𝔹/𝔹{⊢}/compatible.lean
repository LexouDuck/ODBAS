import Mathlib.Data.Bool

-- Define the algebraic structure in question
alias 𝔹 := Bool

-- Define the variables used to express the property
variables (a b c d : 𝔹)
-- Define the infix operator in question
local notation `○` := (⊢)

-- Define the proposition
theorem {a n : 𝔹} : ∀(n : ℕ) ∀(μ : 𝔹ⁿ→?) (a₁ ○ a'₁) ∧ … ∧ (aₙ ○ a'ₙ) ⇒ μ(a₁…aₙ) ○ μ(a'₁…a'ₙ) :=
begin
  -- TODO:proof
end
