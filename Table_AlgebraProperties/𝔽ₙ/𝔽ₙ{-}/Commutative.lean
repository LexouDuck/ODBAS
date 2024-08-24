import Mathlib.Data.Fin.Basic
import Mathlib.FieldTheory.Finite.Basic

-- Define the finite field F_5
def F_5 := ZMod 5

-- Define subtraction in F_5
instance : Sub F_5 where
  sub a b := a - b

-- Prove that subtraction is not commutative in F_5
example : ∃ a b : F_5, a - b ≠ b - a := by
  use (2 : F_5)
  use (3 : F_5)
  -- Prove a - b ≠ b - a for these specific values
  have h : (2 - 3 : F_5) ≠ (3 - 2 : F_5) := by
    -- Simplify and check the concrete values
    simp only [ZMod.sub_eq_add_neg, ZMod.nat_cast_self, ZMod.neg_eq_self_mod, ZMod.nat_cast_mod, ZMod.add_left_neg, ZMod.zero_eq_zero, ZMod.nat_cast_zero]
    -- Since subtraction in F_5 is not commutative, show that these two are not equal
    exact dec_trivial
  exact h
