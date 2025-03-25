import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a b c : ℚp p)
 def IsAnticommutative (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ a b : ℚp p, op a b = - op b a

 theorem addition_is_not_anticommutative : ¬ IsAnticommutative (fun x y => x + y) := by
  unfold IsAnticommutative
  intro h
  let a := 1
  let b := 1
  have h1 : a + b = - (b + a) := h a b 
  have h2 : (1:ℚp p) + 1 = - ((1:ℚp p) + 1) := by
    unfold a at h1
    unfold b at h1
    exact h1

  simp at h2  --So we have 2 = -2 which means 2 + 2 = 0
  have h3: (2 : ℚp p) = - (2 : ℚp p) := h2
  have h4 : (2 : ℚp p) + (2 : ℚp p) = 0 := by
    rw [h3]
    simp
  have h5 : (4: ℚp p) = 0 := h4
  have h6 : (4 : ℚp p) ≠ 0 := by
        norm_cast
        norm_num

  exact False.elim (h6 h5)
