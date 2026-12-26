import Mathlib.Data.Bool.Basic

def relation_bot : Bool → Bool → Prop
| true, true   => false  -- true is not related to itself
| false, false => false  -- false is not related to itself
| _, _         => false  -- neither is related to the other

theorem irreflexive_bot : ∀ (a : Bool), ¬ (relation_bot a a) :=
begin
  intro a,
  cases a,
  { -- Case: a = true
    simp [relation_bot], -- simplifies the definition of relation_bot
    exact false.elim, -- demonstrates that we cannot have true relation
  },
  { -- Case: a = false
    simp [relation_bot],
    exact false.elim,
  }
end
