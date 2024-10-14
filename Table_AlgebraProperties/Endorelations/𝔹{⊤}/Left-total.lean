import Mathlib.Data.Bool.Basic

-- Define the set 𝔹 as Bool (which is the set {true, false})
def B := Bool

-- Define the relation `R` on Bool as the set { (true, true) }
def R : B → B → Prop := λ a b => a = true ∧ b = true

-- Define the left-totality property for a relation
def left_total {α : Type} (R : α → α → Prop) : Prop :=
  ∀ a : α, ∃ x : α, R a x

-- Show that the relation R is not left-total on Bool
theorem R_not_left_total : ¬left_total R := by
  intro h
  -- Consider `a = false`
  specialize h false
  cases h with x hx
  -- We know R false x should hold, but R false x is false by definition
  simp [R] at hx
  -- This simplifies `hx` to `false ∧ ...`, so we can now close the goal
  exact hx.1
