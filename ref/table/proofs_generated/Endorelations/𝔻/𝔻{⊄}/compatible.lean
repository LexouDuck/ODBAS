import Mathlib.Data.Set
import Mathlib.SetTheory

-- Define the algebraic structure in question
alias 𝔻 := Set

-- Define the variables used to express the property
variables (a b c d : 𝔻)
-- Define the infix operator in question
local notation `○` := (⊄)

-- Define the proposition
theorem {a n : 𝔻} : ∀(n : ℕ) ∀(μ : 𝔻ⁿ→?) (a₁ ○ a'₁) ∧ … ∧ (aₙ ○ a'ₙ) ⇒ μ(a₁…aₙ) ○ μ(a'₁…a'ₙ) :=
begin
  -- TODO:proof
end
