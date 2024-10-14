import Mathlib.Data.Bool.Basic

def co_reflexive {α : Type} (R : α → α → Prop) : Prop :=
  ∀ (a b : α), R a b → a = b

-- Define the relation {⊥} on the Boolean type
def bot_relation : Bool → Bool → Prop
| false, false => true
| _, _ => false -- This covers the case where one or both are true

-- Prove that the relation {⊥} is co-reflexive
theorem bot_relation_co_reflexive : co_reflexive bot_relation :=
begin
  intros a b h,
  cases a,
  -- Case: a = false
  { cases b,
    -- Sub-case: b = false
    { exact rfl }, -- If both are false, then a = b
    -- Sub-case: b = true
    { exfalso, exact h }, -- This case is impossible
  },
  -- Case: a = true
  { cases b,
    -- Sub-case: b = false
    { exfalso, exact h }, -- This case is impossible
    -- Sub-case: b = true
    { exact rfl }, -- If both are true, then a = b
  },
end
