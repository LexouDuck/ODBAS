import Mathlib.Data.Nat.Lemmas
import Mathlib.Data.Nat.Basic

-- Prove that lcm is associative
example (a b : ℕ) : Nat.lcm (Nat.lcm a b) a = Nat.lcm a (Nat.lcm b a) :=
begin
  -- Use the associativity property of lcm
  exact Nat.lcm_assoc a b a,
end
