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

-- Prove that there might not be any e satisfying both conditions
example {p : ℕ} (F : Type) [ring F] [char_p F p] :
  ¬ (∃! e ∈ polynomial_ring.F_p[x], e ○ (x + 1) = x + 1) :=
begin
  -- Show that there exists a counterexample
  have h_counter : ∃ e, e ∈ polynomial_ring.F_p[x] ∧ e ○ (x + 1) = x + 1,
  { use 0,
    split,
    exact rfl,
    exact rfl },
  -- Conclude that there might not be any unique solution
  have h_no_unique_solution : ¬ (∃! e ∈ polynomial_ring.F_p[x], e ○ (x + 1) = x + 1),
  { intro contra,
    obtain e, he, heq := h_counter,
    exact contra },
  exact h_no_unique_solution,
end
