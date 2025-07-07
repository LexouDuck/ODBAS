import Mathlib.NumberTheory.Padics.PadicNumbers

variable (p : ℕ) [Fact (Nat.Prime p)]

def IsFlexible (op : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
  ∀ x y : ℚ_[p], op (op x y) x = op x (op y x)

theorem subtraction_is_not_flexible : ¬ IsFlexible p (fun x y : ℚ_[p] => x - y) := by
  unfold IsFlexible
  intro h  -- Assume subtraction is flexible
  
  -- Counterexample with x = 1, y = 2 (as p-adic numbers)
  let x : ℚ_[p] := 1
  let y : ℚ_[p] := 2
  
  -- Apply the flexible property assumption
  have h1 : (x - y) - x = x - (y - x) := h x y
  
  -- Explicitly state we're working with p-adic numbers
  have h2 : ((1 : ℚ_[p]) - (2 : ℚ_[p])) - (1 : ℚ_[p]) = (1 : ℚ_[p]) - ((2 : ℚ_[p]) - (1 : ℚ_[p])) := by
    exact h1
  
  -- Simplify both sides
  have left_eq : ((1 : ℚ_[p]) - 2) - 1 = -2 := by norm_num
  have right_eq : (1 : ℚ_[p]) - (2 - 1) = 0 := by norm_num
  
  -- Combine to get -2 = 0
  rw [left_eq, right_eq] at h2
  
  -- This is a contradiction since -2 ≠ 0 in ℚ_[p]
  have final_contra : (-2 : ℚ_[p]) ≠ 0 := by norm_num
  exact final_contra h2
