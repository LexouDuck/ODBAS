import Mathlib.Data.Rat.Basic

def subtraction (a b : ℚ) : ℚ := a - b

variable (a b c : ℚ)

example : ∃ z : ℚ, ∀ a : ℚ, subtraction a z = a := by
  use 0
  intro a
  dsimp [subtraction]  
  rw [sub_zero]         -- rewrite a - 0 with a
