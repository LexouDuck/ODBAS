import Mathlib.Data.Bool.Basic
import Mathlib.Order.Basic 

def BoolSet : Set Bool := { true, false }

-- Define the relation 'not greater than' (⊥) on Bool
def notGreaterThan (a b : Bool) : Prop :=
  (a = false ∧ b = false) ∨ (a = true ∧ b = true) ∨ (a = false ∧ b = true)

-- Check the relation for pairs in BoolSet
lemma relation_check (a b : Bool) : notGreaterThan a b ↔ (a = b) ∨ (a = false ∧ b = true) := by
  cases a <;> cases b <;> simp [notGreaterThan]

-- Prove the antisymmetry property
lemma antisymmetric_not_greater_than : ∀ (a b : Bool), notGreaterThan a b → notGreaterThan b a → a = b := by
  intros a b h1 h2
  cases a <;> cases b <;> simp at h1 h2
  -- Case 1: Both are false
  all_goals
  { 
    intro h; exact h
  }
  -- Case 2: Both are true
  all_goals
  { 
    intro h; exact h
  }
  -- Case 3: a is false, b is true
  { 
    have : b = false := by
      apply h2
      cases h2 <;> simp
    contradiction
  }
  -- Case 4: a is true, b is false
  { 
    have : a = false := by
      apply h1
      cases h1 <;> simp
    contradiction
  }
