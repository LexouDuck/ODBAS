import Mathlib.Data.Nat
import Mathlib.Data.ZMod
import Mathlib.Data.Finset
import Mathlib.Algebra.Field
import Mathlib.FieldTheory.Finite

-- Define the algebraic structure in question
def 𝔽ₚ {p n} : Type := ℤ/((p+1)*n)%ℤ

-- Define the variables used to express the property
variables (a b c d : 𝔽ₚ)
-- Define the infix operator in question
local notation `○` := (max)

-- Define the proposition
theorem {a b x y : 𝔽ₚ} : ∃!(x : 𝔽ₚ) x ○ a = b ∧ ∃!(y : 𝔽ₚ) a ○ y = b :=
begin
  -- TODO:proof
end
