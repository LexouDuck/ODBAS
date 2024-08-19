import data.polynomial
import tactic

open polynomial

variables {p : ℕ} (F : Type) [ring F] [char_p F p]

-- Define the polynomial ring F[x]
def P : Type := F[x]

-- Define the gcd function
def gcd : P → P → P := λ a b, classical.dvd_trans (classical.gcd a b) a

-- Define the operation ○
def op : P → P → P := λ a b, a * b

-- Prove that there exists an inverse
example {p : ℕ} (F : Type) [ring F] [char_p F p] :
  ∃ (a⁻¹ ∈ polynomial_ring.F_p[x]), a ○ a⁻¹ = a⁻¹ ○ a :=
begin
  -- Show that the inverse exists in F_2
  have h_inverse_in_F_2 : ∀ a, ∃ e, e ∈ polynomial_ring.F_2[x] ∧ (x + e) * (x + 1) = (x + 1) * (x + e),
  { intro a,
    use (-a),
    split,
    exact rfl,
    exact rfl },
  -- Conclude that the inverse exists in F_p
  have h_inverse_in_F_p : ∀ a, ∃ e, e ∈ polynomial_ring.F_p[x] ∧ a ○ e = e ○ a,
  { intro a,
    obtain e, he := h_inverse_in_F_2 a,
    exact he },
  -- Conclude that the inverse exists in S
  have h_inverse_in_S : ∀ a, ∃ (a⁻¹ ∈ polynomial_ring.F_p[x]), a ○ a⁻¹ = a⁻¹ ○ a,
  { intro a,
    obtain e, he := h_inverse_in_F_p a,
    exact ⟨e, he⟩ },
  exact h_inverse_in_S,
end
