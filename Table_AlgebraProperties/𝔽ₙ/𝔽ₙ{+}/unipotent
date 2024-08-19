import data.polynomial
import tactic

open polynomial

variables {p : ℕ} (F : Type) [ring F] [char_p F p]

-- Define the polynomial ring F[x]
def P : Type := F[x]

-- Define the lcm function
def lcm : P → P → P := λ a b, classical.lcm a b

-- Define the operation ⋅
def op : P → P → P := λ a b, a * b

-- Prove that a ⋅ a = b ⋅ b for every nonzero polynomial a and every polynomial b
example {p : ℕ} (F : Type) [ring F] [char_p F p] :
  ∀ a b, (∃c ∈ P, a ⋅ c = b ⋅ c) :=
begin
  -- Show that a ⋅ a = b ⋅ b for F_2
  have h_exists_F_2 : ∀ a b, (∃c ∈ F_2[x], a ⋅ c = b ⋅ c),
  { intro a,
    intro b,
    obtain ⟨c, rfl⟩ := a,
    simp,
  },
  -- Conclude that a ⋅ a = b ⋅ b for every nonzero polynomial a and every polynomial b
  have h_exists_for_all : ∀ a b, (∃c ∈ P, a ⋅ c = b ⋅ c),
  { intro a,
    intro b,
    obtain ⟨c, rfl⟩ := h_exists_F_2 a b,
    exact ⟨c, rfl⟩ },
  exact h_exists_for_all,
end
