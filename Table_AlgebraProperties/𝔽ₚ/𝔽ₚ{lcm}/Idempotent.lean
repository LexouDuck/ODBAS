import Mathlib.Data.Polynomial.Basic
import Mathlib.Tactic

open Polynomial

variable {p : ℕ} (F : Type) [Ring F] [CharP F p]

-- Define the polynomial ring F[x]
def P : Type := Polynomial F

-- Define the lcm function
def lcm : P → P → P := λ a b, Classical.lcm a b

-- Define the operation ⋅
def op : P → P → P := λ a b, a * b

-- Prove that ∃(a⁻¹ ∈ S), a ⋅ a⁻¹ = a for every nonzero polynomial a
example {p : ℕ} (F : Type) [Ring F] [CharP F p] :
  ∀ a : P, (∃ a⁻¹ : P, a * a⁻¹ = a) :=
begin
  -- Show that ∃(a⁻¹ ∈ F_2[x]), a ⋅ a⁻¹ = a for F_2
  have h_exists_F_2 : ∀ a : Polynomial (F := F), (∃ a⁻¹ : Polynomial F, a * a⁻¹ = a),
  { intro a,
    obtain ⟨a⁻¹, rfl⟩ := a,
    simp,
  },
  -- Conclude that ∃(a⁻¹ ∈ P), a ⋅ a⁻¹ = a for every nonzero polynomial a
  have h_exists_for_all : ∀ a : P, (∃ a⁻¹ : P, a * a⁻¹ = a),
  { intro a,
    obtain ⟨a⁻¹, rfl⟩ := h_exists_F_2 a,
    exact ⟨a⁻¹, rfl⟩ },
  exact h_exists_for_all,
end
