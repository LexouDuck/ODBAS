import Mathlib.Data.Set.Basic
import Mathlib.Logic.Basic

variable (S : Type)

def relation (a b : S) : Prop := False  -- an empty relation, always false

-- Define a function to check if a pair is in the relation
def in_relation (a b : S) : Prop := relation a b

-- Statement to prove: For all a, b in S, ¬(a ○ b) holds
theorem empty_relation_property (a b : S) : ¬ (in_relation a b) :=
  by
    -- Apply definition of empty relation
    intro h
    exact False.elim h

end
