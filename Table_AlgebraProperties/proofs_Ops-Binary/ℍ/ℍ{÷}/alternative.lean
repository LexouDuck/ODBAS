import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Quaternion
import Mathlib.GroupTheory.SpecificGroups.Quaternion

-- Define the algebraic structure in question

structure Quaternion where
  re : ℝ -- real part
  i  : ℝ -- imaginary part i
  j  : ℝ -- imaginary part j
  k  : ℝ -- imaginary part k


-- Define the variables used to express the property
variables (a b c d : ℍ)
-- Define the infix operator in question
local notation `○` := (÷)

-- Define the proposition
theorem {a b : ℍ} : (a ○ a) ○ b = a ○ (a ○ b) ∧ (b ○ a) ○ a = b ○ (a ○ a) :=
begin
  -- TODO:proof
end
