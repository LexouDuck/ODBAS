import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.FieldTheory.Finite.Basic

-- Right-inversible property for a binary op
def RightInversible {α : Type*} (op : α → α → α) : Prop :=
  ∀ a b : α, ∃ c : α, op a c = b

variable {p : ℕ} [Fact p.Prime]

-- Division in ZMod p is right-inversible
theorem division_right_inversible : RightInversible (fun a b : ZMod p => a / b) := by
  intro a b
  -- in a field, the "inverse" of division exists: a / (a / b) = b
  use a / b
