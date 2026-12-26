import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite

-- This assumes p is a prime number and the field of order p is represented by ZMod p.
variables (p : ℕ) [Fact (Nat.Prime p)]

-- Import zmod which provides the finite field structure.
open Classical
open ZMod

def Fp : Type := ZMod p

-- Now we prove that every element has an additive inverse.
lemma additive_inverse_exists (a : Fp p) : ∃ b : Fp p, a + b = 0 :=
begin
  -- The additive inverse in ZMod p is -a, and we need to show that this works
  use -a,
  -- By definition of additive inverse in ZMod, -a is indeed the element we need
  exact ZMod.add_neg_eq_zero a,
end
