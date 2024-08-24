import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

-- Define the finite field Fₙ (using ℤ/nℤ, the integers modulo n)
variables (n : ℕ) [Fact (0 < n)]

-- Let's take an element a from ℤ/nℤ
def a : ZMod n := 3  -- Example element in ℤ/nℤ

-- Define the additive inverse of a in ℤ/nℤ
def a_inv : ZMod n := -a

-- Prove that a + (-a) = 0
example : a + a_inv = 0 :=
begin

exact add_right_neg a,
end
