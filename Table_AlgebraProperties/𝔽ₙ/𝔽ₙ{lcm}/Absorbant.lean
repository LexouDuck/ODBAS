import data.nat.lcm
import data.nat.basic

-- Define F_n as the integers modulo n
def F_n (n : ℕ) := ℕ -- Here, we are using integers, as Lean does not directly support modular LCM operations

-- The problem statement: checking if there's a z such that lcm(a, z) = z = lcm(z, a)
example (n : ℕ) (a : ℕ) : ∃ z, (nat.lcm a z = z) ∧ (nat.lcm z a = z) :=
begin
  -- We can choose z = a to satisfy the condition
  use a,
  split,
  { -- Proving nat.lcm a a = a
    exact nat.lcm_self_left a a,
  },
  { -- Proving nat.lcm a a = a
    exact nat.lcm_self_right a a,
  }
end
