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

-- Prove that a ⋅ a⁻¹ = e and a⁻¹ ⋅ a are equivalent for every nonzero polynomial a
example {p : ℕ} (F : Type) [ring F] [char_p F p] :
  ∀ a, (∃a⁻¹ ∈ P, a ⋅ a⁻¹ = e) ∧ (∃a⁻¹ ∈ P, a⁻¹ ⋅ a = e) →
  (∃a⁻¹ ∈ P, a ⋅ a⁻¹ = e) ∧ (∃a⁻¹ ∈ P, a⁻¹ ⋅ a = e) :=
begin
  -- Show that a ⋅ a⁻¹ = e and a⁻¹ ⋅ a are equivalent for F_2
  have h_equivalent_F_2 : ∀ a, (∃a⁻¹ ∈ F_2[x], a ⋅ a⁻¹ = e) ∧ (∃a⁻¹ ∈ F_2[x], a⁻¹ ⋅ a = e) →
    (∃a⁻¹ ∈ F_2[x], a ⋅ a⁻¹ = e) ∧ (∃a⁻¹ ∈ F_2[x], a⁻¹ ⋅ a = e),
  { intro a,
    obtain ⟨a⁻¹, rfl⟩ := a,
    simp,
  },
  -- Conclude that a ⋅ a⁻¹ = e and a⁻¹ ⋅ a are equivalent for every nonzero polynomial a
  have h_equivalent_for_all : ∀ a, (∃a⁻¹ ∈ P, a ⋅ a⁻¹ = e) ∧ (∃a⁻¹ ∈ P, a⁻¹ ⋅ a = e) →
    (∃a⁻¹ ∈ P, a ⋅ a⁻¹ = e) ∧ (∃a⁻¹ ∈ P, a⁻¹ ⋅ a = e),
  { intro a,
    obtain ⟨a⁻¹, rfl⟩ := h_equivalent_F_2 a,
    exact ⟨a⁻¹, rfl⟩ },
  exact h_equivalent_for_all,
end
