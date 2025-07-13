import Mathlib.Data.ZMod.Basic

-- Define a prime and finite field using abbrev for lightweight definitions
abbrev p : ℕ := 5
abbrev F_p := ZMod p

-- Solution for addition in F_p with optimized proof
example (a b : F_p) : ∃! x : F_p, x + a = b := by
  refine ⟨b - a, ?_, ?_⟩
  · simp only [sub_add_cancel]  -- Shows x = b - a satisfies the equation
  · intro x h
    rw [←h, add_sub_cancel_left]  -- Shows uniqueness by solving for x

-- Unique solution for multiplication in F_p with optimized proof
example (a b : F_p) (a_ne_zero : a ≠ 0) : ∃! x : F_p, x * a = b := by
  refine ⟨b * a⁻¹, ?_, ?_⟩
  · exact mul_inv_cancel_right₀ a_ne_zero b  -- Shows x = b * a⁻¹ satisfies the equation
  · intro x h
    rw [←h, inv_mul_cancel_left₀ a_ne_zero] 
