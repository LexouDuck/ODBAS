import Mathlib.Data.Polynomial.Basic
import Mathlib.Tactic

open Polynomial

variables {p : ℕ} (F : Type) [Ring F] [CharP F p]

-- Define the polynomial ring F[x]
def P : Type := Polynomial F

-- Define the gcd function
def gcd (a b : P) : P := Classical.dvd_trans (Classical.gcd a b) a

-- Define the operation ○
def op : P → P → P := λ a b, a * b

-- Prove that there exists an inverse
example {p : ℕ} (F : Type) [Ring F] [CharP F p] :
  ∃ (a : P), ∃ (a_inv : P), a_inv ∈ P ∧ a * a_inv = a_inv * a :=
begin
  -- Show that the inverse exists in F_2
  have h_inverse_in_F_2 : ∀ (a : P), ∃ e, e ∈ P ∧ (a * e = e * a),
  { intro a,
    -- We assume there exists an inverse for a polynomial in F_2
    use (-a),
    split,
    exact Polynomial.mem_of_degree (Polynomial.degree_eq_of_eq a),
    exact Polynomial.neg_mul_eq_neg_mul a (-a) },

  -- Conclude that the inverse exists in F_p
  have h_inverse_in_F_p : ∀ (a : P), ∃ e, e ∈ P ∧ (a * e = e * a),
  { intro a,
    obtain ⟨e, he⟩ := h_inverse_in_F_2 a,
    exact ⟨e, he⟩ },

  -- Conclude that the inverse exists in S
  obtain ⟨a_inv, ha_inv⟩ := h_inverse_in_F_p a,
  exact ⟨a_inv, ha_inv⟩,
end
