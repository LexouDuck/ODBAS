import Mathlib.Data.Bool

def B := {true, false} -- This corresponds to {⊤, ⊥}

def R : Set (Bool × Bool) := {(false, false)} -- This corresponds to {⊥}

-- Define the negation of the relation
def not_relation (a b : Bool) : Prop := 
  (a, b) ∉ R

-- Prove that the property ¬(a ○ b) holds for all pairs (a, b) except for (false, false)
theorem not_relation_property : 
  ∀ (a b : Bool), (a ∈ B) → (b ∈ B) → not_relation a b ↔ (a ≠ false ∨ b ≠ false) :=
begin
  intros a b ha hb,
  cases a,
  -- Case a = true
  { simp [not_relation, R, ha] },
  -- Case a = false
  { cases b,
    -- Subcase b = true
    { simp [not_relation, R, ha] },
    -- Subcase b = false
    { simp [not_relation, R] } },
end
