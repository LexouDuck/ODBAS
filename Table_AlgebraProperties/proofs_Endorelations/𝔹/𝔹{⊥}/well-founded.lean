import Mathlib.Data.Bool

-- Define the algebraic structure in question
alias 𝔹 := Bool

-- Define the variables used to express the property
variables (a b c d : 𝔹)
-- Define the infix operator in question
local notation `○` := (⊥)

-- Define the proposition
theorem {m n : 𝔹} : ∀(Z ⊆ 𝔹 | Z ≠ ∅) ∃(m : Z | ∀(n : Z) (m ○ n)) :=
begin
  -- TODO:proof
end
