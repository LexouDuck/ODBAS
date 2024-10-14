import data.set.basic

def D : Type := { s : set ℕ // s ≠ ∅ } -- Non-empty subsets of natural numbers

def proper_superset (a b : D) : Prop :=
  a.1 ⊃ b.1 -- a is a proper superset of b

theorem quasi_transitive :
  ∀ (a b c : D),
  proper_superset a b → proper_superset b c → 
  ¬ proper_superset b a → ¬ proper_superset c b → 
  proper_superset a c ∧ ¬ proper_superset c a :=
begin
  intros a b c hab hbc hba hcb,
  
  -- Show that a is a proper superset of c
  have h1 : a.1 ⊇ c.1, from set.subset.trans hab.subset hbc.subset,
  
  -- Since a is a proper superset of b and b is not a superset of a,
  -- we can conclude a is a proper superset of c.
  have h2 : c.1 ≠ a.1, from λ h, hba (hbc.1 h),
  
  -- Thus, we have that a is a proper superset of c
  have : a.1 ⊃ c.1, from set.supset_of_ne h2,
  
  -- Now we prove that c is not a proper superset of a
  split,
  { exact this, },
  { intro hac,
    -- c cannot be a proper superset of a
    exact hcb (hac.subset), },
end
