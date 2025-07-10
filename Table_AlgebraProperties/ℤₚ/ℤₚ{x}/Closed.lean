import Mathlib.Data.ZMod.Basic

-- Associativity is already a typeclass instance, but here's the direct proof
theorem zmod_add_assoc (p : ℕ) (a b c : ZMod p) : (a + b) + c = a + (b + c) := 
  add_assoc a b c 

-- Closure is trivial since ZMod is total, but we can state it clearly
theorem zmod_add_closed (p : ℕ) (a b : ZMod p) : a + b ∈ (Set.univ : Set (ZMod p)) := 
  trivial

-- Multiplication associativity is also already known
theorem zmod_mul_assoc (p : ℕ) (a b c : ZMod p) : (a * b) * c = a * (b * c) := 
  mul_assoc a b c

-- Special case of associativity
theorem zmod_mul_spec_assoc (p : ℕ) (a b : ZMod p) : (a * b) * b = a * (b * b) := 
  by rw [mul_assoc]
