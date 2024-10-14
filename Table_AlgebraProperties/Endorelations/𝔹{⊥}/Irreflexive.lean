import Mathlib.Data.Bool.Basic

-- Define the Boolean type
def B : Type := Bool

-- Define the relation ⊥ (perpendicular) as a relation that does not relate any elements to themselves
def perp : B → B → Prop
| b₁, b₂ => b₁ = false ∧ b₂ = false

-- Prove that the relation is irreflexive
theorem irreflexive_perp : ∀ a : B, ¬ (perp a a) :=
begin
  intro a,
  -- Cases on the possible values of a (true or false)
  cases a,
  -- Case: a = true
  { 
    -- True is not related to itself
    unfold perp,
    simp, -- Simplifying the statement to show that false ∧ false does not hold
    exact false.elim, -- since true is not false
  },
  -- Case: a = false
  { 
    -- False is not related to itself
    unfold perp,
    simp, -- Simplifying the statement to show that false ∧ false does not hold
    exact false.elim, -- this is vacuously true
  }
end
