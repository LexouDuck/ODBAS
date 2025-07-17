import Mathlib.Data.Set.Basic

variable {S : Type} (circ : S → S → S)

def is_identity (e : S) : Prop :=
  ∀ a : S, circ a e = a ∧ circ e a = a

theorem unique_identity (e₁ e₂ : S) :
    is_identity circ e₁ → is_identity circ e₂ → e₁ = e₂ := by
  intro h₁ h₂
  -- Using e₁'s right identity property on e₂
  have h₁_right := (h₁ e₂).right  -- circ e₁ e₂ = e₂
  -- Using e₂'s left identity property on e₁
  have h₂_left := (h₂ e₁).left    -- circ e₁ e₂ = e₁
  -- Now combine these equalities
  rw [←h₁_right, h₂_left]
