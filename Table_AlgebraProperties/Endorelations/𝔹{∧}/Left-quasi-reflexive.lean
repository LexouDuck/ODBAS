import Mathlib.Data.Bool.Basic

-- Define the relation {⊥} for Bool
def relation_bott : Bool → Bool → Prop
| true, true   => false
| true, false  => true
| false, true  => true
| false, false => false

-- Left-Quasi-Reflexivity property
def left_quasi_reflexive : Prop :=
  ∀ (a b : Bool), relation_bott a b → relation_bott a a

-- Show that left-quasi-reflexivity does not hold for the relation {⊥}
example : ¬ left_quasi_reflexive := by
  -- Provide a counterexample
  intro h
  -- Choose a = true and b = false
  have h1 : relation_bott true false := rfl
  have h2 : relation_bott true true := h true false h1
  -- We know that relation_bott true true = false, leading to a contradiction
  exact h2
