import Mathlib

variable (p : ℕ) [Fact (Nat.Prime p)]

-- Since ℚₚ is a field, addition is associative by definition. Therefore, for all a, b, c ∈ ℚₚ:
-- (a + b) + c = a + (b + c)
def IsAssociative (p : ℕ) [Fact (Nat.Prime p)] (op : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
  ∀ a b c : ℚ_[p], op (op a b) c = op a (op b c)

theorem addition_is_associative : IsAssociative p (fun x y => x + y) := by
  unfold IsAssociative
  intro a b c
  simp [add_assoc]

theorem addition_is_associative' : IsAssociative p (fun x y => x + y) := by
  unfold IsAssociative
  intro a b c
  apply add_assoc

theorem addition_is_associative'' : IsAssociative p (fun x y => x + y) := by
  unfold IsAssociative
  intro a b c
  rfl

-- import Mathlib.Data.Padic.Basic
-- variable (p : ℕ) [Fact (Nat.Prime p)] (a b c : ℚ_[p])
-- def IsAssociative (op : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
--   ∀ a b c : ℚ_[p], op (op a b) c = op a (op b c)
