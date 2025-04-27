import Mathlib.Data.Real.Basic

 def complex_add (a b : ℂ) : ℂ := ⟨a.re + b.re, a.im + b.im⟩
 example (a b c : ℂ) : complex_add (complex_add a b) c = complex_add a (complex_add b c) := by
  rw [complex_add]
 

  simp

  rw [add_assoc a.re b.re c.re]
  rw [add_assoc a.im b.im c.im]

  --This completes the proof
  rfl

 example (a b c : ℚ) : (a + b) + c = a + (b + c) := by

  rw [add_assoc a b c]
