import Mathlib.Data.Rat.Basic


def S : Type := Rat
def op (a b : S) : S := a - b

-- Check if the zero potent property holds: ∀ a ∈ S, a ○ a = 0
theorem zero_potent_property (a : S) : op a a = 0 := by
  -- unfolding the definition of op:
  unfold op
  -- use the fact that a - a = 0
  simp

theorem zero_potent_property_holds : ∀ a : S, op a a = 0 := by
  -- Introduce a variable a
  intro a
  -- Apply the zero_potent_property theorem
  apply zero_potent_property a

theorem not_associative : ¬ ∀ a b c : S, op a (op b c) = op (op a b) c := by
  push_neg -- Rewrite to existential negation form
  use 1, 1, 1 -- Provide a, b, c values
  unfold op -- Replace op notation
  simp
  norm_num
