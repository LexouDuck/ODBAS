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
  ¬ (∃ e ∈ polynomial_ring.F_p[x], e ○ (x + 1) = x + 1) :=
begin
  -- Show that x + 1 is irreducible over F_p
  have h_irred : ∀ a b, a * (x + 1) + b ≠ 0,
  { intro a b,
    have h_neq : a + b ≠ 0,
    { intro contra,
      have h : ∃ c, c * (a + b) = 1,
      { use 1 / (a + b),
        exact ⟨(a + b).reciprocal⟩ },
      obtain rfl := congr_arg (_ * _) h_neq h,
      exact rfl },
    have h_not_divisible : ∀ c, c * (x + 1) ≠ a + b,
    { intro c,
      have h_eq : c * (x + 1) = (c * x + c) + 1,
      { congr_arg (_ * _) rfl },
      have h_divides : (a + b) ∣ (c * x + c),
      { apply dvd_of_mul_sub_right _ _ _ _ _ _ (congr_arg (_ * _) h_neq).symm },
      obtain contra := h_not_divisible,
      exact h_not_divisible, },
  -- Show that x + 1 is the only polynomial satisfying e * (x + 1) = 0
  have h_unique : ∀ e, e ∈ polynomial_ring.F_p[x] → e * (x + 1) ≠ 0 → e * (x + 1) ≠ x + 1,
  { intro e,
    assume he, assume contra,
    apply congr_arg (_ * _) he,
    exact contra },
  -- Conclude that there might not be any e satisfying both conditions
  have h : ¬ (∃ e ∈ polynomial_ring.F_p[x], e ○ (x + 1) = x + 1),
  { use classical.not_forall_of_exists_not _ _ _ _ _ _ _ },
  exact h,
end
