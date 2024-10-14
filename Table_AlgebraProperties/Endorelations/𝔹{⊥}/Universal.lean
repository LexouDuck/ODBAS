import Mathlib.Data.Bool.Basic
import Mathlib.Init.Set

-- Define the Boolean set
def B : Set Bool := { true, false }

-- Define the relation `⊥`
def not_superset (a b : Bool) : Prop :=
  a = false ∧ b = false

-- Prove that the relation is not universal
theorem not_right_total (a b : Bool) : ¬ (not_superset a b) :=
begin
  -- Case analysis on a and b
  cases a,
  -- Case 1: a = true
  { cases b,
    -- Subcase: b = true
    { exact false.elim (not_superset true true) },
    -- Subcase: b = false
    { exact false.elim (not_superset true false) } },
  -- Case 2: a = false
  { cases b,
    -- Subcase: b = true
    { exact false.elim (not_superset false true) },
    -- Subcase: b = false
    { exact true, } }
end
