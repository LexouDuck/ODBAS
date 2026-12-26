import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field

-- Define the finite field F_p (where p is a prime number)
example (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p) : ∃! e : ZMod p, a + e = a :=
begin
  -- The unique element is 0
  use 0,
  split,
  { -- Prove that 0 satisfies the condition
    exact add_zero a,
  },
  { -- Prove that 0 is the unique element that satisfies the condition
    intros y hy,
    calc
      y = y + 0    : by rw [add_zero]
      ... = 0      : by rw [←hy, add_zero]
  }
end
