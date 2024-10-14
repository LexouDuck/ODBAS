import Mathlib.Data.Bool

def B : Type := Bool

def bot_relation : B → B → Prop
| false, false => true
| _, _ => false

-- Check if the relation is the identity relation
theorem identity_property (a b : B) : 
  (bot_relation a b) ↔ (a = b) :=
begin
  -- We consider two cases for a and b
  cases a,
  -- Case when a = true
  { cases b,
    -- Subcase when b = true
    { exact false_iff_true_false.1 (not_false (true)) },
    -- Subcase when b = false
    { exact false_iff_true_false.1 (not_false (false)) } },
  -- Case when a = false
  { cases b,
    -- Subcase when b = true
    { exact false_iff_true_false.1 (not_false (true)) },
    -- Subcase when b = false
    { exact true_iff_true.2 rfl } }
end
