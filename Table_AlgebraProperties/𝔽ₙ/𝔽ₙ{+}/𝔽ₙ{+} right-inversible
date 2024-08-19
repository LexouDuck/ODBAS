import data.zmod.basic

-- Define the finite field Fₙ (using ℤ/nℤ, the integers modulo n)
variables (n : ℕ) [fact (0 < n)]

-- Let's take an element a from ℤ/nℤ
def a : zmod n := 3  -- Example element in ℤ/nℤ

-- Define the additive inverse of a in ℤ/nℤ
def a_inv : zmod n := -a

-- Prove that a + (-a) = 0
example : a + a_inv = 0 := by
  -- Lean's simplifier should be able to prove this
  exact add_right_neg a
