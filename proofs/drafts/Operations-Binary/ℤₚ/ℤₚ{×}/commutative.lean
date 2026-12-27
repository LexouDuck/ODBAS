import Mathlib.Data.ZMod.Basic

-- Commutativity of addition in ℤₚ: a + b = b + a
theorem zmod_add_comm (p : ℕ) (a b : ZMod p) : a + b = b + a := 
  add_comm a b

-- Commutativity of multiplication in ℤₚ: a * b = b * a
theorem zmod_mul_comm (p : ℕ) (a b : ZMod p) : a * b = b * a := 
  mul_comm a b
