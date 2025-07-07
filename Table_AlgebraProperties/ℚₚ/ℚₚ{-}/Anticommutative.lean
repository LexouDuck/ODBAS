import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic.Ring

variable (p : ℕ) [Fact (Nat.Prime p)] (a b : ℚ_[p])

/-- An operation is anticommutative if op a b = -op b a for all a, b -/
def IsAnticommutative (op : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
  ∀ a b : ℚ_[p], op a b = - (op b a)

theorem subtraction_is_anticommutative : 
    IsAnticommutative (fun (x y : ℚ_[p]) => x - y) := by
  intro a b
  -- First convert both subtractions to additions
  rw [sub_eq_add_neg, sub_eq_add_neg]
  -- Now we need to show: a + -b = -(b + -a)
  -- Distribute the negation on the right side:
  rw [neg_add]
  -- Now we have: a + -b = -b + -(-a)
  rw [neg_neg]
  -- Now we have: a + -b = -b + a
  exact add_comm a (-b)

theorem subtraction_is_anticommutative' : 
    IsAnticommutative (fun (x y : ℚ_[p]) => x - y) := by
  intro a b
  -- This handles all steps automatically
  ring_nf
  rw [add_comm]
