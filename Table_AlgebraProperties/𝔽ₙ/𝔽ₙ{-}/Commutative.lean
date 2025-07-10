import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

-- Define the finite field F₅
abbrev F₅ := ZMod 5

-- Subtraction is already defined for ZMod, so no need to redefine it
-- Prove that subtraction is not commutative in F₅
example : ∃ a b : F₅, a - b ≠ b - a := by
  use 2, 3  -- More concise syntax for multiple uses
  -- Simplify the expressions
  simp only [sub_eq_add_neg]
  -- Compute the concrete values
  norm_num
  -- The goal reduces to 4 ≠ 1, which is true
  exact by decide
