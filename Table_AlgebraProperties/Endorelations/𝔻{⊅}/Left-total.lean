import data.set.basic

-- Define the set D as an example
def D : set ℕ := {1, 2, 3}

-- Define the relation ⊅ as "not a superset"
def not_superset (a b : ℕ) : Prop :=
  ¬ (a ⊇ b)  -- Here, `a` and `b` are considered as sets; this relation might be context-specific

-- Define the relation ⊅ on ℕ
def relation (a b : ℕ) : Prop :=
  not_superset (set.singleton a) (set.singleton b)  -- Example: singletons in ℕ

-- Define the relation ⊅ as a set of pairs
def ⊅ : set (ℕ × ℕ) :=
  { (1, 2), (2, 3), (3, 1) }

-- Define the left-total property for the relation ⊅
def is_left_total (R : set (ℕ × ℕ)) : Prop :=
  ∀ (a : ℕ), ∃ (x : ℕ), (a, x) ∈ R

-- Prove that ⊅ is left-total on D
theorem left_total_example : is_left_total ⊅ :=
begin
  -- Show that every element in D has a related element in ⊅
  intros a,
  -- Case analysis on the value of a
  cases a with
  | 1 =>
    use 2,
    exact ⟨1, 2, by simp [⊅]⟩
  | 2 =>
    use 3,
    exact ⟨2, 3, by simp [⊅]⟩
  | 3 =>
    use 1,
    exact ⟨3, 1, by simp [⊅]⟩
end
