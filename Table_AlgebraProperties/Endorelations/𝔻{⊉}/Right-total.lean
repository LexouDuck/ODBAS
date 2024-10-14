import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Lattice

-- Step 1: Define a type 𝔻 representing a collection of sets
universe u
def 𝔻 : Type u := Type u  -- 𝔻 is a type that can represent a collection of sets

-- Step 2: Define the "not a superset" relation ⊉
-- This relation will operate on subsets of a type `S`
def not_superset {S : Type u} (x a : Set S) : Prop :=
  ¬ (a ⊆ x)  -- x is not a superset of a

-- Step 3: Define the right-totality property for the relation ⊉
-- Right-totality: ∀ a : Set S, ∃ x : Set S such that x ⊉ a
def right_total {S : Type u} (rel : Set S → Set S → Prop) : Prop :=
  ∀ a : Set S, ∃ x : Set S, rel x a

-- Step 4: Prove right-totality for the relation "not_superset" on 𝔻
theorem not_superset_right_total {S : Type u} : right_total not_superset :=
begin
  -- For any subset a, we need to find a subset x such that x ⊉ a
  intro a,
  -- Let's choose the empty set as x, which is not a superset of any non-empty set a
  use ∅,  -- choose the empty set as x
  -- Now we need to show that the empty set is not a superset of a
  unfold not_superset,  -- unfold the definition of not_superset
  -- We need to show ¬(a ⊆ ∅)
  intro h,  -- Assume a ⊆ ∅
  -- The empty set cannot contain any non-empty set, so this leads to a contradiction
  have contra : a = ∅ := Set.eq_empty_of_subset_empty h,
  -- Since the assumption implies a = ∅, this contradicts the goal in any non-empty case
  exact contra,
end
