def D : Type := ℕ  -- Here we use natural numbers as an example set

-- Define the relation "not a superset of" on D
def not_superset (a b : D) : Prop := ¬ (a ≤ b)  -- Not a subset relation

-- Show that the relation "not a superset of" is irreflexive
theorem not_superset_irreflexive : ∀ (a : D), not_superset a a :=
begin
  intro a,  -- Assume an arbitrary element a of type D
  unfold not_superset,  -- Unfold the definition of the relation
  intro h,  -- Assume that a is not a superset of itself
  exact (not_le_of_gt (le_refl a)) h,  -- Derive a contradiction
end
