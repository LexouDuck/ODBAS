import data.polynomial
import tactic

open polynomial

variables {p : ℕ} (F : Type) [ring F] [char_p F p]

-- Define the polynomial ring F[x]
def P : Type := F[x]

-- Define the gcd function
def gcd : P → P → P := λ a b, classical.dvd_trans (classical.gcd a b) a

-- Define the operation ⋅
def op : P → P → P := λ a b, a * b

-- Prove associativity of the operation
example {p : ℕ} (F : Type) [ring F] [char_p F p] :
  ∀ a b c, ((a ⋅ b) ⋅ c = a ⋅ (b ⋅ c)) :=
begin
  -- Show that associativity holds in F_2
  have h_associative_in_F_2 : ∀ a b c, ((a * b) * c = a * (b * c)),
  { intro a,
    intro b,
    intro c,
    use [a * b] [c],
    split,
    exact rfl,
    exact rfl },
  -- Conclude that associativity holds in S
  have h_associative_in_S : ∀ a b c, ((a ⋅ b) ⋅ c = a ⋅ (b ⋅ c)),
  { intro a,
    intro b,
    intro c,
    obtain ab, hab := h_associative_in_F_2 a b c,
    exact ⟨ab, hab⟩ },
  exact h_associative_in_S,
end
