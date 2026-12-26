import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Defs

-- Assume we are working in the ring of integers modulo n
variable {n : ℕ} [hp : Fact (Nat.Prime n)] (a b c : ZMod n)

-- Define the notion of a unit in the modular arithmetic context
def is_unit (a : ZMod n) : Prop :=
  ∃ (b : ZMod n), a * b = 1

-- Prove that if a is a unit, multiplication by a is injective
theorem mul_left_injective (h : is_unit a) (b c : ZMod n) (h_eq : a * b = a * c) : b = c :=
begin
  -- Extract the unit property
  cases h with a_inv ha_inv,
  -- Assume that a * b = a * c
  -- Multiply both sides by the inverse of a
  have h_mul : a_inv * (a * b) = a_inv * (a * c),
  { rw [h_eq] },
  -- Apply associativity of multiplication
  rw [mul_assoc, mul_assoc] at h_mul,
  -- Simplify using the fact that a_inv * a = 1
  rw [ha_inv, one_mul] at h_mul,
  -- Conclude that b = c
  exact h_mul,
end

-- Example usage
example (h : is_unit a) (b c : ZMod n) (h_eq : a * b = a * c) : b = c :=
mul_left_injective h b c h_eq

end
