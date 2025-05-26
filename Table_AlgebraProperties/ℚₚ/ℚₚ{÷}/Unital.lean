import Mathlib.Data.Qadic.Basic

variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚp p)

def IsUnital (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∃ (e : ℚp p), ∀ (x : ℚp p), op x e = x ∧ op e x = x

theorem division_is_not_Unital : ¬ IsUnital (fun x y => x / y) := by
  unfold IsUnital
  intro h
  
  
  -- y / 1 = y -> True
  -- Let 1 be some value and check from that point
  -- 1 / y  /= y

  cases' h with y h1
  --Apply assumption if for all values, there also exists it
  cases' h1 with h2 h3
  --If so it may also be split up with two statements where the 1 follows 1
  --let y : ℚp p := 2

  --Apply theorems to 1 / y == 1 if it may not exist as it claims


  --have h5 : 2 / y = 2 ∧ y / 2 = 2 := h3 y

  --There exist two cases where the code follows

  --let 1 / 2 = 1
  --have h6: 2 / 1 = 2 ∧ 1 / 2 = 2 := by
  --  unfold y at h5
  --  exact h5
  --have h7 : (2 : ℚp p) = 2 ∧ 1 / 2 = 2 := by
  --      simp at h6
  --      exact h6
  -- Apply division to find the conclusion
  -- Create inequality where the math becomes invalid

  --have h8 : (2: ℚp p) ≠ (1 / 2) := by
  --      norm_num
        --Add if number can be divided


  --exact h8 h9

  specialize h3 0
  cases' h3 with h3_left h3_right
  have : y ≠ 0 := by
    intro hy
    simp [hy] at h3_right
  have : (0 : ℚp p) ≠ 0 := by norm_num
  exact this h3_right
