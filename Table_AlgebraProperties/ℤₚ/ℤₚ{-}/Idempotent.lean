import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

theorem subtraction_not_idempotent {p : Nat} [Fact (2 ≤ p)] :
  ∃ x : ZMod p, x - x ≠ x := by
  use (1 : ZMod p)
  simp only [ZMod.sub_self]
  norm_num
  exact one_ne_zero

theorem subtraction_not_associative_1 {p : Nat} [Fact (3 ≤ p)] :
  ∃ a b : ZMod p, (a - b) - b ≠ a - (b - b) := by
  use (0 : ZMod p), (1 : ZMod p)
  simp only [ZMod.sub_self]
  norm_num
  decide

theorem subtraction_not_associative_2 {p : Nat} [Fact (3 ≤ p)] :
  ∃ a b c : ZMod p, (a - b) - c ≠ a - (b - c) := by
  use (0 : ZMod p), (1 : ZMod p), (1 : ZMod p)
  simp only [ZMod.sub_self]
  norm_num
  decide
