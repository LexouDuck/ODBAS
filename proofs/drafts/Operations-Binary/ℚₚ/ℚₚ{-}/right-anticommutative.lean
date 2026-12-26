import Mathlib.NumberTheory.Padics.PadicNumbers

variable (p : ℕ) [Fact (Nat.Prime p)] (a b c : ℚ_[p])

def IsRightAnticommutative (op : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
  ∀ a b : ℚ_[p], op a b = - op b b  -- Note the right value is used twice

theorem subtraction_is_not_right_anticommutative : ¬ IsRightAnticommutative p (fun x y : ℚ_[p] => x - y) := by
  unfold IsRightAnticommutative
  intro h  -- Assume subtraction is right-anticommutative
  
  -- Counterexample with a = 0, b = 1
  let a : ℚ_[p] := 0
  let b : ℚ_[p] := 1
  
  -- Apply the assumption
  have h1 : a - b = - (b - b) := h a b
  
  -- Substitute values and simplify
  have h2 : (0 : ℚ_[p]) - 1 = - (1 - 1) := by
    unfold a at h1; unfold b at h1
    exact h1
  
  -- Simplify to -1 = 0
  simp at h2
  have h3 : -1 = 0 := h2
  
  -- This implies 1 = 0
  have h4 : 1 = 0 := by
    rw [← neg_eq_zero] at h3
    exact neg_inj h3
  
  -- But we know 1 ≠ 0
  have h5 : 1 ≠ 0 := by norm_num
  
  -- Contradiction
  exact h5 h4
