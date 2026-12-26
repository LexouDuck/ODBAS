import Mathlib.Data.Set.Basic

-- Define a set S
variables {S : Type} [Setoid S]

-- Define the identity relation on S
def identity_rel (S : Type) : Set (S × S) :=
  { p | p.1 = p.2 }

-- Show that for the identity relation, (a, b) ∈ identity_rel S if and only if a = b
theorem identity_rel_property {S : Type} (a b : S) :
  (a, b) ∈ identity_rel S ↔ a = b :=
begin
  -- By definition of identity_rel
  simp [identity_rel],
end
