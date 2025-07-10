import Mathlib.Data.ZMod.Basic

variable {n : ℕ} [Fact (0 < n)]

def sub_op (x y : ZMod n) : ZMod n := x - y

example : ¬ ∀ x y z : ZMod n, sub_op x (sub_op y z) = sub_op (sub_op x y) (sub_op x z) := by
  -- Provide a specific counterexample for n=5
  let n := 5
  let x := (2 : ZMod n)
  let y := (3 : ZMod n)
  let z := (1 : ZMod n)
  have h : sub_op x (sub_op y z) ≠ sub_op (sub_op x y) (sub_op x z) := by
    simp [sub_op]
    -- Calculate both sides
    norm_num
  exact λ H, h H
