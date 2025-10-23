import Mathlib.Data.ZMod.Basic

/-! 
Properties of addition in ℤₚ (integers modulo p)
-/

variable (p : ℕ)

/-- Unital property for addition in ℤₚ: 0 is the additive identity -/
theorem zmod_add_unital (a : ZMod p) : a + 0 = a ∧ 0 + a = a := 
  ⟨by simp, by simp⟩

/-!
Note: The following two theorems demonstrate associativity in two forms:
1. A special case where c = b
2. The general case for arbitrary c
-/

/-- Special case of associativity: (a + b) + b = a + (b + b) -/
theorem zmod_add_assoc_special (a b : ZMod p) : (a + b) + b = a + (b + b) :=
  add_assoc a b b

/-- General associativity of addition in ℤₚ -/
theorem zmod_add_assoc (a b c : ZMod p) : (a + b) + c = a + (b + c) :=
  add_assoc a b c
