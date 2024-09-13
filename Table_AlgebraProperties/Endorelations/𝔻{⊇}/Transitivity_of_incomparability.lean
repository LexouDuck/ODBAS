import data.nat.basic
def D := ℕ
def superset (a b : D) : Prop := a ≥ b

-- Define the negation of the superset relation
def not_superset (a b : D) : Prop := ¬ (superset a b)

-- State the property: If a is not a superset of b and b is not a superset of c,
-- then a should not be a superset of c
theorem incomparability_transitivity (a b c : D) :
  (not_superset a b ∧ not_superset b c) → not_superset a c :=
begin
  -- Introduce the hypotheses
  intro h,
  cases h with h1 h2,
  
  -- Unfold definitions to work with the underlying logic
  unfold not_superset at *,
  intro h3,
  
  -- Use `h3` which is the assumption `a ⊇ c`
  -- We need to derive a contradiction using `h1` and `h2`
  -- `h1` is `¬(a ⊇ b)` and `h2` is `¬(b ⊇ c)`
  have h4 : a ≥ b := by contradiction,
  have h5 : b ≥ c := by contradiction,
  
  -- Combine `h4` and `h5` to derive that `a ≥ c`
  exact h3 (le_trans h4 h5),
end
