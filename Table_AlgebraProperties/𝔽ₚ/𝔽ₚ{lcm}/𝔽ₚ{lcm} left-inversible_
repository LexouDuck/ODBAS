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

-- Prove that there exists an element a⁻¹ such that a⁻¹ ⋅ a = e
example {p : ℕ} (F : Type) [ring F] [char_p F p] :
  ∀ a, ∃a⁻¹ ∈ P, a⁻¹ ⋅ a = e :=
begin
  -- Show that there exists an element a⁻¹ such that a⁻¹ ⋅ a = e for F_2
  have h_exists_F_2 : ∀ a, ∃a⁻¹ ∈ F_2[x], a⁻¹ ⋅ a = e,
  { intro a,
    use [x - 1],
    simp,
  },
  -- Conclude that there exists an element a⁻¹ such that a⁻¹ ⋅ a = e for every nonzero polynomial a
  have h_exists_for_all : ∀ a, ∃a⁻¹ ∈ P, a⁻¹ ⋅ a = e,
  { intro a,
    obtain ⟨a⁻¹, rfl⟩ := h_exists_F_2 a,
    exact ⟨a⁻¹, rfl⟩ },
  exact h_exists_for_all,
end
