import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

variable (n : ℕ) [Fact (0 < n)]

-- Let a be an arbitrary element of ZMod n
variable (a : ZMod n)

-- Define the additive inverse of a
def a_inv : ZMod n := -a

-- Prove that a + (-a) = 0
example : a + a_inv = 0 := by
  exact add_right_neg a
