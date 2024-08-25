import Mathlib.Data.Polynomial
import Mathlib.Tactic

open Polynomial

variables {p : ℕ} (F : Type) [Ring F] [CharP F p]

-- Define the polynomial ring F[x]
def P : Type := Polynomial F

-- Define the gcd function
def gcd : P → P → P := λ a b, Classical.dvd_trans (Classical.gcd a b) a

-- Define the operation ⋅
def op : P → P → P := λ a b, a * b

-- Prove that there exists an inverse
example {p : ℕ} (F : Type) [Ring F] [CharP F p] :
  ∃ (a_inv : P), ∃ (e : P), a_inv ∈ P ∧ a * a_inv = e :=
begin
  -- Show that the inverse exists in F_2
  have h_inverse_in_F_2 : ∀ a : Polynomial (ZMod 2), ∃ e, e ∈ P ∧ (Polynomial.X + e) * (Polynomial.X + 1) = Polynomial.X,
  { intro a,
    use (-a),
    split,
    exact rfl,
    exact rfl },
  
  -- Conclude that the inverse exists in S
  have h_inverse_in_S : ∀ a, ∃ (a_inv : P), a_inv ∈ P ∧ a * a_inv = 1,
  { intro a,
    obtain ⟨e, he₁, he₂⟩ := h_inverse_in_F_2 a,
    exact ⟨e, he₁, by rw [he₂]⟩ },
  
  exact h_inverse_in_S,
end
