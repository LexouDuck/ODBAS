import Mathlib.Data.ZMod.Basic
 

 -- Addition in ℤₚ is NOT anti-commutative in general.
 theorem zmod_add_not_anticomm (p : ℕ) (a b : ZMod p) : ¬ (a + b = -(b + a)) ∨ ((2 : ℕ) : ZMod p) = 0 := by
   intro h
   by_cases h2 : ((2 : ℕ) : ZMod p) = 0
   · right
     exact h2
   · left
     intro contra
     have h' : a + b = -(b + a) := contra
     have h'' : a + b = -b - a := by simp [h']
     have h''' : a + b = -a - b := by rw [ZMod.add_comm b a] at h' ; simp [h']
     have h'''' : a + b + a + b = 0 := by
       rw [h''' at h'']
       simp at h''
       exact h''
     have h''''' : (2 : ℕ) * (a + b) = 0 := by
       simp [Nat.cast_add, Nat.cast_mul] at h''''
       exact h''''
     have h'''''': (2 : ZMod p) * (a + b) = 0 := by
       simp [Nat.cast_add, Nat.cast_mul] at h'''''
       exact h'''''
     have h''''''': (2 : ZMod p) * (a + b) = (0 : ZMod p) := h'''''
 

     have h8 : (2 : ZMod p) = 0 

 -- Multiplication in ℤₚ is NOT anti-commutative in general.
 theorem zmod_mul_not_anticomm (p : ℕ) (a b : ZMod p) : ¬ (a * b = -(b * a)) ∨ ((2 : ℕ) : ZMod p) = 0 := by
   intro h
   by_cases h2 : ((2 : ℕ) : ZMod p) = 0
   · right
     exact h2
   · left
     intro contra
     have h' : a * b = -(b * a) := contra
     have h'' : a * b + b * a = 0 := by simp [h']
     have h''' : a * b = -b * a := h'
     have h4 : a * b = - a * b := by rw [ZMod.mul_comm b a] at h' ; exact h'
     have h5 : a*b + a*b = 0 := by rw [h4 at h''] ; exact h''
     have h6 : (2 : ℕ) * (a * b) = 0 := by
       simp [Nat.cast_add, Nat.cast_mul] at h5
       exact h5
     have h7 : (2 : ZMod p) * (a * b) = (0 : ZMod p) := by
       simp [Nat.cast_add, Nat.cast_mul] at h6
       exact h6
     have h8 : (2 : ZMod p) = 0 
