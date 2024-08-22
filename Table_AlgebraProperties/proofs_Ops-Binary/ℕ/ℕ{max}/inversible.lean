import Mathlib.Data.Nat

-- Define the algebraic structure in question

-- Define the variables used to express the property
variables (a b c d : ℕ)
-- Define the infix operator in question
local notation `○` := (max)

-- Define the proposition
theorem {a e : ℕ} : ∃(a⁻¹ : ℕ) a ○ a⁻¹ = e = a⁻¹ ○ a :=
begin
  -- TODO:proof
end
