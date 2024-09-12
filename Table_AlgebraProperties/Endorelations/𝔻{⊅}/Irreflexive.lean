import Mathlib.SetTheory.Basic
import Mathlib.Data.Set.Basic

-- Define the property of irreflexivity
def irreflexive {α : Type*} (R : α → α → Prop) : Prop :=
  ∀ (a : α), ¬ R a a

-- Define the set 𝔻 (for demonstration purposes, we'll use ℕ as a stand-in)
def D : Set (Set ℕ) := {s | s ⊆ {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}}  -- Example set: subsets of natural numbers less than 10

-- Define the relation ⊅ on the set D
def not_subset_relation (A B : Set ℕ) : Prop :=
  ¬ (A ⊆ B)  -- Relation: A ⊅ B if A is not a subset of B

-- Prove that the relation ⊅ is irreflexive
example : irreflexive (λ A B, not_subset_relation A B) :=
begin
  -- To prove irreflexivity, show that for any set A, (A, A) is not in the relation
  intros A,
  -- By definition of not_subset_relation, we need to show ¬ (A ⊆ A)
  -- but A is always a subset of itself
  exact not_subset_iff_subset.mpr (Set.subset.refl A),
end
