import Mathlib.Data.Qadic.Basic

variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚp p)

def IsUnipotent (x : ℚp p) : Prop :=
  ∀ n : ℕ, n > 0 → ((x - 1) ^ n : ℚp p) = 0

theorem zero_is_not_Unipotent : ¬IsUnipotent (0 : ℚp p) := by
    unfold IsUnipotent
    intro h

    -- Find n = 1.
    let n : ℕ := 1

    --Show n > 0
    have h1 : n > 0 := by
        norm_num

    -- Now show if exist some x and n then there is 0
    have h2 : ((0 : ℚp p) - 1) ^ n = 0 := by
        --unfold n at h
        apply h
        apply h1
    -- However, is this is actually true???
    have h3 : (-1: ℚp p) = 0 := by
        simp at h2
        exact h2
    --This only shows how simp would create it

    --Contradiction, if -1 = 0

    have h4 : (-1 : ℚp p) ≠ 0 := by
        norm_num

    exact h4 h3
