import Mathlib.Data.ZMod.Basic

-- Define p as a prime number
def p : ℕ := 5

-- Define F_p as the finite field with p elements
def F_p := ZMod p

-- Prove that (a + a) + b = (a + a) if and only if b = 0
example (a b : F_p) : (a + a) + b = (a + a) ↔ b = 0 := by
  constructor
  · intro h
    -- Use `add_assoc` and `add_left_eq_self` to handle the proof
    rw [← add_assoc] at h
    exact add_left_eq_self.mp h
  · intro h
    -- Simplify using `add_zero`
    simp [h]

-- Prove that b + (a + a) = (a + a) if and only if b = 0
example (a b : F_p) : b + (a + a) = (a + a) ↔ b = 0 := by
  constructor
  · intro h
    -- Use `add_right_eq_self` to handle the proof
    exact add_right_eq_self.mp h
  · intro h
    -- Simplify using `zero_add`
    simp [h]
