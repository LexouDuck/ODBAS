import data.set.basic

-- Define the type D as sets of natural numbers
def D : Type := set ℕ

-- Define the relation ⊅ (not a superset) on D
def not_superset (a b : D) : Prop :=
  ¬ (a ⊇ b)  -- a is not a superset of b

-- Define the property of being right-euclidean for a relation
def is_right_euclidean (R : D → D → Prop) : Prop :=
  ∀ (a b c : D), R a b → R a c → R b c

-- Check whether the ⊅ relation is right-euclidean
def check_right_euclidean : Prop :=
  is_right_euclidean not_superset

-- Prove that the ⊅ relation is not right-euclidean
theorem not_superset_not_right_euclidean : ¬ check_right_euclidean :=
begin
  unfold check_right_euclidean,
  unfold is_right_euclidean,
  intro h,  -- Assume ⊅ is right-euclidean

  -- Provide a counterexample
  -- Let a = {1}, b = {1}, and c = {2}
  let a : D := {1},
  let b : D := {1},
  let c : D := {2},

  -- Show that a ⊅ b and a ⊅ c hold
  have hab : not_superset a b,
  { -- {1} is not a proper superset of itself
    unfold not_superset,
    intro h_superset,
    exact h_superset 1 (by simp),
  },
  
  have hac : not_superset a c,
  { -- {2} is not a subset of {1}
    unfold not_superset,
    intro h_superset,
    have : 1 ∈ {2} := h_superset 1 (by simp),
    simp at this,
  },

  -- Now, according to the right-euclidean property, we should have b ⊅ c
  -- But this is false: {1} ⊇ {1}, so ¬ (b ⊅ c)
  have hbc : not_superset b c,
  { -- {1} ⊇ {2} is false
    unfold not_superset,
    exact λ h_superset, h_superset 2 (by simp),
  },
  
  -- We reach a contradiction, so ⊅ is not right-euclidean
  apply hbc,
  apply h a b c hab hac,
end
