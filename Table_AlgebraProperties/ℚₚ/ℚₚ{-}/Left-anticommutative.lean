import Mathlib.NumberTheory.Padics.PadicNumbers

variable (p : ℕ) [Fact (Nat.Prime p)] (a b c : ℚ_[p])

def IsLeftAnticommutative (op : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
  ∀ a b : ℚ_[p], op a b = - op a b 

theorem subtraction_is_not_left_anticommutative : ¬ IsLeftAnticommutative p (fun x y : ℚ_[p] => x - y) := by
  unfold IsLeftAnticommutative
  intro h  -- Assume subtraction IS left-anticommutative
  
  -- Counterexample with a = 1, b = 0
  let a : ℚ_[p] := 1
  let b : ℚ_[p] := 0
  
  -- Apply the assumption
  have h1 : a - b = - (a - b) := h a b
  
  -- Simplify to 1 = -1
  simp at h1
  have h2 : (1 : ℚ_[p]) = -1 := h1
  
  -- Add 1 to both sides to get 2 = 0
  have h3 : (2 : ℚ_[p]) = 0 := by
    rw [← add_zero (2 : ℚ_[p])]
    nth_rw 1 [← h2]
    rw [← add_assoc, add_left_neg, zero_add]
  
  -- 2 ≠ 0 in ℚ_[p] when p ≠ 2
  have h4 : (2 : ℚ_[p]) ≠ 0 := by
    norm_num
    exact (NeZero.ne 2)
  
  exact h4 h3
