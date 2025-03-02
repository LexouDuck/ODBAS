import Mathlib.Data.Rat.Basic

def S : Type := Rat
def op (a b : S) : S := a - b

-- The left unar property: if a ○ b = c ○ d, then a = c
def left_unar (a b c d : S) : Prop :=
  op a b = op c d → a = c

theorem not_left_unar : ¬∀ (a b c d : S), left_unar a b c d := by
  push_neg  

  -- We need to find a, b, c, d such that a ○ b = c ○ d, but a ≠ c.
  use 1, 2, 2, 3   --  a = 1, b = 2, c = 2, d = 3

  -- Now we need to prove that: (1 - 2 = 2 - 3) ∧ (1 ≠ 2)

  constructor

  -- First, prove 1 - 2 = 2 - 3
  · rw [op]
    rw [op]
    simp  
    -- now we just need to show (-1 : ℚ) = -1, which is trivial
    exact rfl

  -- Second, prove 1 ≠ 2
  · simp  
