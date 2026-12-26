import Mathlib.Algebra.Field.Basic

variable {F : Type*} [Field F]

theorem neg_add_comm (a b : F) : a + b = (-b) + a ↔ b = -b := by
  constructor
  · intro h
    -- Rewrite RHS to make addition commutative: (-b) + a = a + (-b)
    rw [add_comm (-b) a] at h
    -- Now h is a + b = a + (-b), so we can cancel a using add_left_inj
    exact add_left_inj a |>.mp h
  · intro h
    -- Substitute b = -b into the goal
    rw [h]
    -- Now the goal is a + (-b) = (-(-b)) + a
    rw [neg_neg]  -- Simplify -(-b) to b
    -- Now the goal is a + (-b) = b + a
    rw [add_comm b a]  -- Rewrite b + a as a + b
    -- Now the goal is a + (-b) = a + b
    rw [h]  -- Substitute b = -b again to close the loop
