import Mathlib.Data.Rat.Basic
import Mathlib.Algebra.Ring.Basic


def S := Rat
def op (a b : S) : S := a - b
def divisible_property (a b c : S) : Prop :=
  (op a c = op b c) → (a = b) ∧ ((op c a = op c b) → (a = b))

theorem divisible_property_holds (a b c : S) : divisible_property a b c := by
  -- Show the implication holds
  intro h


  constructor

  -- Given a - c = b - c, we want to show a = b
  rw [op] at h
  rw [op] at h
  
  -- Add c to both sides
  have h2 := Eq.add_right h c
  simp at h2
  assumption

  
  intro h_right

  -- Given c - a = c - b, we want to show a = b
  rw [op] at h_right
  rw [op] at h_right
  
  -- Subtract c from both sides
  have h2_right := Eq.sub_left h_right c
  simp at h2_right
  
  -- Negate both sides
  have h3_right : -a = -b := by
    exact h2_right

  -- Multiply by -1
  have h4_right : -(-a) = -(-b) := by
    rw [neg_neg a]
    rw [neg_neg b]
    assumption

  exact h4_right
