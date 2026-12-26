import Mathlib.Init.Data.Nat.Basic

-- Define the set D as natural numbers
def D : Type := ℕ

-- Define the superset relation as natural number comparison
def superset (a b : D) : Prop := a ≥ b

-- Prove that superset relation is not antitransitive
theorem superset_not_antitransitive : ∃ (a b c : D), (superset a b ∧ superset b c) ∧ (superset a c) :=
begin
  -- Use specific examples to show superset is not antitransitive
  use 3,
  use 2,
  use 1,
  -- Show that 3 ≥ 2 and 2 ≥ 1 hold
  split,
  {
    split,
    {
      exact nat.le_refl 3, -- 3 ≥ 2
    },
    {
      exact nat.le_refl 2, -- 2 ≥ 1
    }
  },
  -- Show that 3 ≥ 1 also holds
  exact nat.le_refl 3, -- 3 ≥ 1
end
