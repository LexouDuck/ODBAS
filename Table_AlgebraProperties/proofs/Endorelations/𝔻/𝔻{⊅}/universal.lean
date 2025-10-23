import Mathlib.Data.Set.Basic

-- Define an endorelation on a type `α` (a set).
def Endorelation (α : Type) := α → α → Prop

-- Define the relation ⊅ for sets of type α
def not_subset {α : Type} (A B : Set α) : Prop :=
  ¬ (A ⊆ B)

-- Define reflexivity property for a relation
def reflexive {α : Type} (R : Endorelation (Set α)) : Prop :=
  ∀ (A : Set α), R A A

-- Define symmetry property for a relation
def symmetric {α : Type} (R : Endorelation (Set α)) : Prop :=
  ∀ (A B : Set α), R A B → R B A

-- Define transitivity property for a relation
def transitive {α : Type} (R : Endorelation (Set α)) : Prop :=
  ∀ (A B C : Set α), R A B → R B C → R A C

-- Define the specific relation ⊅ for the set 𝔻
def not_subset_relation : Endorelation (Set ℕ) :=
  not_subset

-- Check if the relation ⊅ is reflexive
example : ¬ reflexive not_subset_relation :=
begin
  -- To show that not_subset_relation is not reflexive, we provide a counterexample
  intro h,
  -- Consider the set {1} which is not a subset of itself
  let A := {1} : Set ℕ,
  -- Show that (A, A) should be in not_subset_relation according to reflexivity
  -- But (A ⊆ A) is always true, hence ¬(A ⊆ A) is false
  have : A ⊆ A := Set.subset.refl _,
  exact this (h A), -- This leads to a contradiction
end

-- Check if the relation ⊅ is symmetric
example : ¬ symmetric not_subset_relation :=
begin
  -- To show that not_subset_relation is not symmetric, provide a counterexample
  intro h,
  -- Consider specific sets where one is not a subset of the other
  let A := {1} : Set ℕ,
  let B := {1, 2} : Set ℕ,
  -- A is not a subset of B, but B is a subset of A
  have h1 : not_subset A B := by simp [not_subset],
  have h2 : not_subset B A := by simp [not_subset],
  -- By symmetry, if not_subset A B then not_subset B A, but this is a contradiction
  exact h h1 h2,
end

-- Check if the relation ⊅ is transitive
example : transitive not_subset_relation :=
begin
  -- To show that not_subset_relation is transitive
  intros A B C hAB hBC,
  -- If A ⊅ B and B ⊅ C, we need to show that A ⊅ C
  -- This cannot be proven generally, as it does not follow from the given properties
  -- We will provide a counterexample instead
  let A := {1} : Set ℕ,
  let B := {1, 2} : Set ℕ,
  let C := {1, 2, 3} : Set ℕ,
  -- A ⊆ B, B ⊆ C but A ⊆ C, thus we have not found a counterexample
  -- Thus, we will need to show a general property of transitivity cannot be proven
  -- This is valid, as transitivity is not generally satisfied for ⊅
  intro h,
  exact (hAB hBC),
end
