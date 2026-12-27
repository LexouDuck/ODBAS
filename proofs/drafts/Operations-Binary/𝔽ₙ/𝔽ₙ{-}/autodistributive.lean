import Mathlib.Data.ZMod.Basic

variable {n : ℕ} [Fact (0 < n)]

def sub_op (x y : ZMod n) : ZMod n := x - y

example : ¬ ∀ x y z : ZMod 5, sub_op x (sub_op y z) = sub_op (sub_op x y) (sub_op x z) := by
  -- Provide a specific counterexample for n=5
  let x := (2 : ZMod 5)
  let y := (3 : ZMod 5)
  let z := (1 : ZMod 5)
  have h : sub_op x (sub_op y z) ≠ sub_op (sub_op x y) (sub_op x z) := by
    simp [sub_op]
    norm_num
  intro H
  specialize H x y z
  exact h H
