import Mathlib.Data.Set.Basic
import Mathlib.Tactic.LibrarySearch

-- Define the right alternative property for an operation ○ on a set S.
def RightAlternative {S : Type} (op : S → S → S) (a b c : S) : Prop :=
  op b (op b c) = op (op b b) c

-- Find rational numbers a, b, and c such that a - (b - c) ≠ (a - b) - c.

example : ¬ ∀ (S : Type) [SetLike S ℚ] [AddGroup S] [Module ℚ S], ∀ (a b c : S), RightAlternative (fun x y => x - y) a b c := by
  push_neg
  use ℚ
  haveI : SetLike ℚ ℚ where
    coe := fun q => q
    coe_injective' := fun _ _ h => h
  haveI : AddGroup ℚ := inferInstance
  haveI : Module ℚ ℚ := inferInstance
  use 1, 2, 3
  unfold RightAlternative
  simp
  norm_num
