import Mathlib.Data.Bool

-- Define the algebraic structure in question
alias 𝔹 := Bool

-- Define the variables used to express the property
variables (a b c d : 𝔹)
-- Define the infix operator in question
local notation `○` := (⇒)

-- Define the proposition
theorem {a e : 𝔹} : ∃(a⁻¹ : 𝔹) a ○ a⁻¹ = e = a⁻¹ ○ a :=
begin
  -- TODO:proof
end
