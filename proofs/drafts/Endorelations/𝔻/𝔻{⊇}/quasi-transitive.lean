import Mathlib

-- Define a type for the set D
variable {D : Type}

-- Define the superset relation as a binary relation on D
def superset (a b : D) : Prop := a ⊇ b

-- Theorem: quasi-transitivity of the superset relation
theorem quasi_transitivity (a b c : D)
  (hab : superset a b) (hbc : superset b c)
  (hnb : ¬superset b a) (hnc : ¬superset c b) :
  superset a c ∧ ¬superset c a :=
begin
  -- Prove that `a ⊇ c`
  split,
  { -- By transitivity of superset relation
    exact superset.trans hab hbc },
  { -- Prove that `¬(c ⊇ a)` using contradiction
    intro hca,
    -- Derive a contradiction from the assumption `c ⊇ a`
    have hcb : superset c b, from superset.trans hca hab,
    -- This contradicts the assumption `¬(c ⊇ b)`
    exact hnc hcb }
end
