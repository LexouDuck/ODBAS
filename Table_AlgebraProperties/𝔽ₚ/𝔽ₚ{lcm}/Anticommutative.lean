import Mathlib.Data.Polynomial.Basic
import Mathlib.Tactic

open polynomial

variables {p : ℕ} (F : Type) [ring F] [char_p F p]

-- Define the polynomial ring F[x]
def P : Type := F[x]

-- Define the lcm function
def lcm : P → P → P := λ a b, classical.lcm a b

-- Define the operation ⋅
def op : P → P → P := λ a b, a * b

-- Prove that a ⋅ b = (b⁻¹) ⋅ a for every polynomial a and every polynomial b
example {p : ℕ} (F : Type) [ring F] [char_p F p] :
  ∀ a b, a * b = ((b⁻¹) * b) + 1 :=
begin
  -- Show that a ⋅ b = (b⁻¹) ⋅ a for F_2
  have h_exists_F_2 : ∀ a b, a * b = ((b⁻¹) * b) + 1,
  { intro a,
    intro b,
    obtain ⟨c, rfl⟩ := a,
    simp,
  },
  -- Conclude that a ⋅ b = (b⁻¹) ⋅ a for every polynomial a and every polynomial b
  have h_exists_for_all : ∀ a b, a * b = ((b⁻¹) * b) + 1,
  { intro a,
    intro b,
    obtain ⟨c, rfl⟩ := h_exists_F_2 a b,
    exact ⟨c, rfl⟩ },
  exact h_exists_for_all,
end
