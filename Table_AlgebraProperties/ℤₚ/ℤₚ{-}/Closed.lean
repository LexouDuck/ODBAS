import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

theorem zmod_sub_closed (p : Nat) (a b : ZMod p) : a - b ∈ (Set.univ : Set (ZMod p)) := by
  trivial
theorem zmod_neg_eq_sub_self (p : Nat) (a : ZMod p) : -a = 0 - a := rfl

-- Subtraction in ZMod p is not associative (counterexample for p=3)
theorem zmod_sub_not_assoc : ¬ ∀ (p : Nat) (a b c : ZMod p), (a - b) - c = a - (b - c) := by
  push_neg
  use 3  -- modulus p = 3
  let a : ZMod 3 := 0
  let b : ZMod 3 := 1
  let c : ZMod 3 := 1
  use a, b, c
  simp  -- evaluate both sides
  -- Left side: (0 - 1) - 1 = (2) - 1 = 1 mod 3
  -- Right side: 0 - (1 - 1) = 0 - 0 = 0 mod 3
  -- So 1 ≠ 0, which shows subtraction is not associative
  decide
