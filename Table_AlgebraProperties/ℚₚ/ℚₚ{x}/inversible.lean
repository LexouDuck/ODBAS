import Mathlib.Data.Qadic.Basic

variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚp p)

def IsInvertible : Prop :=
  ∀ x : ℚp p, x * x = 0

theorem zero_return : ¬IsInvertible := by
  unfold IsInvertible
  intro h
  let x : ℚp p := 1

  -- Apply The invertable Property, if anything is greater then x it must return zero
  have h1 : x = 0 := apply h
  have h2 : (1 : ℚp p)  = 0 := by
      unfold x at h1
      apply h1
      --ring at h1


  have h3 : (1 : ℚp p) ≠ 0 := by norm_num

  exact h3 h2
