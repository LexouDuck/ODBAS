import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Basic

-- Let's define some variables
variables (n : ℕ) [Fact (n > 1)] (a : ZMod n) (z : ZMod n)

-- Open the locale for big operators
open_locale BigOperators

-- Check if `a` is a unit
def is_unit (a : ZMod n) : Prop :=
  ∃ b : ZMod n, a * b = 1

-- Suppose `a` is a unit
variable (ha : is_unit a)

-- If `a` is a unit, we can find its inverse
def a_inv : ZMod n :=
  Classical.some ha

-- This gives us the property that `a * a_inv = 1`
def a_inv_property : a * a_inv = 1 :=
  Classical.some_spec ha

-- Now we explore the equation `z * (a_inv - 1) = 0`
def div_equation_satisfied (z : ZMod n) : Prop :=
  z * (a_inv - 1) = 0

-- Prove that `z * (a_inv - 1) = 0` for any `z`
theorem division_equation_satisfied (z : ZMod n) : div_equation_satisfied z :=
begin
  -- By definition of div_equation_satisfied
  simp only [div_equation_satisfied],
  -- We want to prove `z * (a_inv - 1) = 0`
  have h_eq : z * (a_inv - 1) = 0,
  { 
    -- We know that `a * a_inv = 1`, so
    -- `a_inv` is the multiplicative inverse of `a` in `ZMod n`
    -- Hence, `z * (a_inv - 1) = z * (a_inv - a * a_inv) = z * (0) = 0`
    -- We simplify `a_inv - a * a_inv` to `0`
    rw [a_inv_property, sub_self],
    exact zero_mul z,
  },
  exact h_eq,
end
