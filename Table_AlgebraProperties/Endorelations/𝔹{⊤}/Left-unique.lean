import Mathlib.Data.Bool

-- Define the Boolean set
def BoolSet : Set Bool := {true, false}

-- Define the relation (only true is related to itself)
def topRelation : Set (Bool × Bool) := {(true, true)}

-- Proving left-uniqueness for the relation {top}
theorem left_unique (a b c : Bool) (H1 : (a, b) ∈ topRelation) (H2 : (c, b) ∈ topRelation) : a = c :=
begin
  -- The only case where (a, b) and (c, b) can both be true
  cases a,
  { -- Case a = true
    cases H1,
    cases H2,
    exact rfl,  -- a = c = true
  },
  { -- Case a = false
    cases H1,  -- This leads to a contradiction since (false, b) cannot be in topRelation
  }
end
