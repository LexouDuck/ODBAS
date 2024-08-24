import Mathlib.Data.Nat.Lcm
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Gcd

-- Define the LCM operation for natural numbers
open Nat

-- Prove that lcm(a, a) = a
lemma lcm_idempotent (a : ℕ) : lcm a a = a :=
begin
  -- By definition, lcm(a, a) = a if a is a non-negative integer
  exact lcm_self_left a,
end

-- Prove that (lcm(a, a)) ∘ b = (lcm(a, a)) = b ∘ (lcm(a, a))
lemma lcm_commutative_property (a b : ℕ) : 
  (lcm a a) = a ∧
  (lcm a a) * b = b * (lcm a a) :=
begin
  -- Apply the idempotent property of lcm
  split,
  { exact lcm_idempotent a, },
  {
    -- By commutativity of lcm
    exact lcm_comm a b,
  },
end
