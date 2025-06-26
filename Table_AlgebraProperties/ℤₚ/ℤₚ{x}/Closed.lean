import Mathlib.Data.ZMod.Basic
 
 theorem zmod_add_assoc (p : ℕ) (a b c : ZMod p) : (a + b) + c = a + (b + c) := by
   apply ZMod.nat_cast_inj.mp
   simp [Nat.cast_add]
   exact add_assoc
 
 theorem zmod_add_closed (p : ℕ) (a b : ZMod p) : a + b ∈ (Set.univ : Set (ZMod p)) := by
   trivial

 theorem zmod_mul_assoc (p : ℕ) (a b c : ZMod p) : (a * b) * c = a * (b * c) := by
   apply ZMod.nat_cast_inj.mp
   simp [Nat.cast_mul]
   exact mul_assoc
 

 -- Define the proposition that multiplication in ℤₚ is closed.
 theorem zmod_mul_closed (p : ℕ) (a b : ZMod p) : a * b ∈ (Set.univ : Set (ZMod p)) := by
   trivial
 

 -- Define the proposition that (a * b) * b = a * (b * b) for all a, b ∈ ℤₚ.
 theorem zmod_mul_spec_assoc (p : ℕ) (a b : ZMod p) : (a * b) * b = a * (b * b) := by
   apply ZMod.nat_cast_inj.mp
   simp [Nat.cast_mul]
   exact mul_assoc a b b
