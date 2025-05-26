import Mathlib.Data.Qadic.Basic

variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚp p)

def IsZeropotent (op : ℚp p → ℚp p → ℚp p) (x : ℚp p) : Prop :=
  ∃ n : ℕ, n > 0 ∧ (x ^ n : ℚp p) = 0

theorem zero_is_zeropotent_for_multiplication : IsZeropotent (fun x y => x * y) 0 := by
  unfold IsZeropotent
  use 1  -- Choose n = 1
  constructor
  · -- n > 0
    norm_num
  · -- x^n = 0
    show (0 : ℚp p) ^ (1 : ℕ) = 0
    simp

theorem one_is_not_zeropotent_for_multiplication : ¬ IsZeropotent (fun x y => x * y) 1 := by
  unfold IsZeropotent
  intro h -- Assume 1 IS zeropotent

  -- If 1 is zeropotent then there exist a power of n such that
  -- then 1^n = 0 where n > 0
  -- However, since 1^n = 1 always for any n. 


  specialize h

  --Create a power for which the 1 follows.
  cases' h with n h
  cases' h with hpos hpow
  --have hnpos : n > 0 := hpos
  have hpow : (1 : ℚp p) ^ n = 0 := hpow
  have hpow2: (1: ℚp p) = 0 := by
    simp at hpow
    exact hpow

  have hneq : (1 : ℚp p) ≠ 0 := by norm_num

  exact hneq hpow2
