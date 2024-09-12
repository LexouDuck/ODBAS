import data.set.basic

-- Define the set 𝔻
def D : Type := ℕ  -- Example: Let D be the set of natural numbers

-- Define the relation ⊅ (not a subset)
def not_subset (a b : D) : Prop := ¬ (a ≤ b)

-- Define left-uniqueness
def left_unique (R : D → D → Prop) : Prop :=
  ∀ a b c : D, R a b → R a c → b = c

-- Define right-uniqueness
def right_unique (R : D → D → Prop) : Prop :=
  ∀ a b c : D, R b a → R c a → b = c

-- Define the relation ⊅ on D
def not_subset_relation : D → D → Prop := not_subset

-- Proof that ⊅ is not left-unique
theorem not_left_unique :
  ¬ left_unique not_subset_relation :=
begin
  -- Assume for contradiction that ⊅ is left-unique
  by_contradiction h,
  -- Choose specific elements to show a counterexample
  let a := 1,
  let b := 2,
  let c := 3,
  -- Show that a ⊅ b and a ⊅ c, but b ≠ c
  have h1 : not_subset_relation a b := by simp [not_subset],
  have h2 : not_subset_relation a c := by simp [not_subset],
  -- b ≠ c
  have h3 : b ≠ c := by simp,
  -- Conclude contradiction with left-uniqueness
  exact h (a b c h1 h2),
end

-- Proof that ⊅ is not right-unique
theorem not_right_unique :
  ¬ right_unique not_subset_relation :=
begin
  -- Assume for contradiction that ⊅ is right-unique
  by_contradiction h,
  -- Choose specific elements to show a counterexample
  let a := 1,
  let b := 2,
  let c := 3,
  -- Show that b ⊅ a and c ⊅ a, but b ≠ c
  have h1 : not_subset_relation b a := by simp [not_subset],
  have h2 : not_subset_relation c a := by simp [not_subset],
  -- b ≠ c
  have h3 : b ≠ c := by simp,
  -- Conclude contradiction with right-uniqueness
  exact h (a b c h1 h2),
end
