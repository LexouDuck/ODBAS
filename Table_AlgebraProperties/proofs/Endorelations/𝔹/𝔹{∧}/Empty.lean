import Mathlib.Data.Set.Basic

inductive 𝔹
| bot : 𝔹    -- Represents ⊥ (false)
| top : 𝔹    -- Represents ⊤ (true)

open 𝔹

-- Step 2: Define the empty relation ○ on 𝔹
def empty_relation (a b : 𝔹) : Prop := False

-- Step 3: Prove ¬(a ○ b) for all a, b ∈ 𝔹
theorem not_related_empty (a b : 𝔹) : ¬(empty_relation a b) :=
begin
  -- empty_relation a b is always False, so ¬(empty_relation a b) holds
  intro h,     -- Assume empty_relation a b holds
  cases h,     -- But it can't, because it's False by definition
end
