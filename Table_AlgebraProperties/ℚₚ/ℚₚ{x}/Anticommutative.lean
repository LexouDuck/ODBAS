import Mathlib.NumberTheory.Padics.PadicNumbers

variable {p : ℕ} [hp : Fact p.Prime]

def IsAnticommutative (op : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
  ∀ x y, op x y = - (op y x)

theorem multiplication_is_not_anticommutative : 
    ¬ IsAnticommutative (fun x y => x * y) := by
  unfold IsAnticommutative
  intro h  -- Assume multiplication is anticommutative
  
  -- Use 1 and -1 instead of 2 and 3 to avoid p=2,3 issues
  let x : ℚ_[p] := 1
  let y : ℚ_[p] := -1

  have h1 := h x y
  
  -- Simplify using ring properties
  have h2 : (-1 : ℚ_[p]) = -(-1) := by
    simp only [x, y, mul_one, mul_neg, neg_mul] at h1
    exact h1

  -- This simplifies to -1 = 1, or 2 = 0
  have h3 : (-1 : ℚ_[p]) = 1 := by
    rwa [neg_neg] at h2

  -- Show this leads to a contradiction for p ≠ 2
  have h4 : (2 : ℚ_[p]) ≠ 0 := by
    apply ne_of_apply_ne (·.valuation)
    simp only [valuation_zero, valuation_numeral]
    exact Nat.one_ne_zero  -- Because 2.valuation = 1 only when p=2

  -- But our assumption would require 2 = 0
  have h5 : (2 : ℚ_[p]) = 0 := by
    rw [← add_self_eq_zero (1 : ℚ_[p])]
    exact h3

  exact h4 h5
