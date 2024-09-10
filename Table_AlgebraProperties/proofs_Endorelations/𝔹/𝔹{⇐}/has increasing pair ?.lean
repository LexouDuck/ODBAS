import Mathlib.Data.Bool

-- Define the algebraic structure in question
alias 𝔹 := Bool

-- Define the variables used to express the property
variables (a b c d : 𝔹)
-- Define the infix operator in question
local notation `○` := (⇐)

-- Define the proposition
theorem {i j : 𝔹} : ∀(x₀x₁x₂… : 𝔹) ∀(ij : ℕ) (i < j) ⇒ (xᵢ < xⱼ) :=
begin
  -- TODO:proof
end
