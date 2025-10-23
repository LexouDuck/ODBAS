import Mathlib.Algebra.Polynomial
import Mathlib.Tactic

open Polynomial

variables {p : ℕ} (F : Type) [Ring F] [CharP F p]

-- Define the polynomial ring F[x]
def P : Type := Polynomial F

-- Define the lcm function
def lcm : P → P → P := λ a b, a.lcm b

-- Define the operation ⋅ (multiplication in this case)
def op : P → P → P := λ a b, a * b

-- Prove associativity of the operation
example {p : ℕ} (F : Type) [Ring F] [CharP F p] :
  ∀ a b c, op (op a b) c = op a (op b c) :=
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


  intros a b c,
  -- Use the fact that polynomial multiplication is associative
  exact Polynomial.mul_assoc a b c,
end
