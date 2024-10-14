import Mathlib.Data.Bool.Basic

def B : Type := Bool

def not_superset : B → B → Prop
| false, false => false  
| _, _ => true           

instance : Decidable (not_superset true true) :=
  if h : true = true then isFalse (by exact h) else isTrue (by contradiction)

instance : Decidable (not_superset false false) :=
  if h : false = false then isFalse (by exact h) else isTrue (by contradiction)

def is_reflexive (R : B → B → Prop) : Prop :=
  ∀ (x : B), R x x

example : ¬ is_reflexive not_superset := by
  intro h
  -- For true
  have h_true : not_superset true true := h true
  -- not_superset true true evaluates to false
  exact h_true

