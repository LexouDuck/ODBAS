import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

variable (n : ℕ) [Fact (0 < n)]
variable (a : ZMod n)

/-- The additive inverse of `a` in `ZMod n`. -/
def a_inv : ZMod n := -a

/-- A number plus its additive inverse equals zero. -/
example : a + a_inv n a = 0 := by
  rw [a_inv]
  ring
