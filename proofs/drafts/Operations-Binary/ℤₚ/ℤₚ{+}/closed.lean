import Mathlib.Data.ZMod.Basic

variable (p : ℕ) [Fact p.Prime]

-- Non-trivial closure property: sum of units is either a unit or zero
theorem zmod_add_units (a b : (ZMod p)ˣ) :
    (a + b : ZMod p).val = 0 ∨ IsUnit (a + b : ZMod p) := by
  rcases eq_or_ne p 2 with rfl | hp
  · -- Case p = 2
    fin_cases a <;> fin_cases b <;> simp
  · -- Case p > 2
    by_cases h : (a + b : ZMod p) = 0
    · left; exact h
    · right
      apply isUnit_of_mul_eq_one _ _
  

-- Special multiplicative identity: (1 + 1)^2 in characteristic 2
theorem zmod_sq_special (a : ZMod 2) : (1 + 1) * a = 0 := by
  simp [ZMod.char_two]

-- Non-trivial associativity proof using structure
theorem zmod_add_assoc (a b c : ZMod p) : (a + b) + c = a + (b + c) := by
  -- Convert to integers modulo p
  apply ZMod.val_injective
  simp only [ZMod.val_add, ZMod.val_add]
  exact Int.add_assoc a.val b.val c.val
