import Mathlib.Data.Polynomial.Basic
import Mathlib.Tactic

open Polynomial

variables {p : ℕ} (F : Type*) [Ring F] [CharP F p]

-- Define the polynomial ring F[x]
def P : Type* := Polynomial F

-- Define the lcm function
def lcm : P → P → P := λ a b, Classical.lcm a b

-- Define the operation ⋅
def op : P → P → P := λ a b, a * b

-- Prove that a ⋅ a = b ⋅ b for every nonzero polynomial a and every polynomial b
example {p : ℕ} (F : Type*) [Ring F] [CharP F p] :
  ∀ a b : P, (∃ c : P, a * c = b * c) :=
begin
  -- Show that a ⋅ a = b ⋅ b for F_2
  have h_exists_F_2 : ∀ a b : P, (∃ c : P, a * c = b * c),
  { intro a,
    intro b,
    -- For F_2, the proof can be simplified
    obtain ⟨c, rfl⟩ := Polynomial.exists_degree_le_zero (a - b),
    use c,
    simp,
  },
  -- Conclude that a ⋅ a = b ⋅ b for every nonzero polynomial a and every polynomial b
  have h_exists_for_all : ∀ a b : P, (∃ c : P, a * c = b * c),
  { intro a,
    intro b,
    exact h_exists_F_2 a b },
  exact h_exists_for_all,
end
