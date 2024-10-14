import Mathlib.Data.Bool.Basic

def B : Type := Bool

-- Define the relation R = { ⊥ }
def R (a b : B) : Prop := a = false ∧ b = false

-- Prove that R is symmetric
theorem symmetric_R : ∀ (a b : B), R a b → R b a :=
begin
  intros a b h,
  -- Unpack the hypothesis h
  cases h with h1 h2,
  -- Show that if a = ⊥ and b = ⊥, then b = ⊥ and a = ⊥
  exact ⟨h1, h2⟩,
end
