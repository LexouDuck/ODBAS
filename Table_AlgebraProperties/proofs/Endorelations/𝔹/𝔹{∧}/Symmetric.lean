import Mathlib.Data.Bool.Basic

-- Define the set B as the boolean type
def B := Bool

-- Define the relation {⊥} as a relation on B
def relation : B → B → Prop
| false, false => true    -- ⊥ ⊥
| _, _ => false            -- all other pairs

-- Show that the relation is symmetric
theorem relation_symmetric : ∀ (a b : B), relation a b → relation b a :=
begin
  intros a b h,
  -- Check all cases for a and b
  cases a; cases b;
  -- When both are false, the relation holds in both directions
  exacts [h, false.elim h, false.elim h, false.elim h],
end
