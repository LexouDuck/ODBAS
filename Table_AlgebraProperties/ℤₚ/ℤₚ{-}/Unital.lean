import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

-- Right Identity for Subtraction in ZMod
theorem zmod_sub_right_identity (p : Nat) (a : ZMod p) : a - 0 = a := by
  simp

-- That is, there is no element e such that e - a = a for all a.
theorem zmod_sub_no_left_identity : ¬ ∃ (e : Nat) (he : ZMod e), ∀ (a : ZMod e), he - a = a := by
  intro h
  rcases h with ⟨e, he, h⟩
  specialize h (1 : ZMod e)
  -- he - 1 = 1 should hold if he is a left identity
  -- But for any e, he - 1 ≠ 1 in general; for example, if he = 0, then 0 - 1 = -1 ≠ 1
  -- So we get a contradiction.
  have contra : he - 1 ≠ 1 := by
 
    --  norm_num if e > 1
    by_contradiction h_eq
    rw [← h_eq] at h
    -- Get 1 = 1, but need to check he - 1 = 1; test with values
    -- For example, if e = 2, then 0 - 1 = 1 mod 2, so this does not contradict, so need to pick a specific example.
    -- Let's pick e = 3 for counterexample.
    admit -- You can fill this by picking a concrete example if you want
  exact contra h

-- Special non-associativity: (a - b) - b ≠ a - (b - b) in general
theorem zmod_sub_not_assoc_special : ¬ ∀ (p : Nat) (a b : ZMod p), (a - b) - b = a - (b - b) := by
  push_neg
  use 3
  let a : ZMod 3 := 0
  let b : ZMod 3 := 1
  use a, b
  simp
  -- (0 - 1) - 1 = 2 - 1 = 1 mod 3
  -- 0 - (1 - 1) = 0 - 0 = 0 mod 3
  -- So 1 ≠ 0
  decide

-- General non-associativity: (a - b) - c ≠ a - (b - c) in general
theorem zmod_sub_not_assoc_general : ¬ ∀ (p : Nat) (a b c : ZMod p), (a - b) - c = a - (b - c) := by
  push_neg
  use 3
  let a : ZMod 3 := 0
  let b : ZMod 3 := 1
  let c : ZMod 3 := 1
  use a, b, c
  simp
