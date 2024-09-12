import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Lattice

-- Define a set 𝔻
def D : Set (Set ℕ) :=
  { s | s ⊆ {1, 2} }

-- Define the relation ⊅ on the set 𝔻
def relation_D : Set ((Set ℕ) × (Set ℕ)) :=
  { (a, b) | a ⊅ b }

-- Define a predicate for a relation being quasi-transitive
def is_quasi_transitive (R : Set (S × S)) : Prop :=
  ∀ (a b c : S), (a, b) ∈ R → (b, c) ∈ R → ¬(b, a) ∈ R → ¬(c, b) ∈ R → ((a, c) ∈ R ∧ ¬(c, a) ∈ R)

-- Prove that the relation ⊅ on the set 𝔻 is quasi-transitive
theorem quasi_transitivity_D : is_quasi_transitive relation_D :=
begin
  intros a b c ha hb nba ncb,
  split,
  { -- Proof for (a, c) ∈ relation_D
    -- Since (a, b) ∈ relation_D and (b, c) ∈ relation_D,
    -- a is not a subset of b and b is not a subset of c,
    -- we need to show a is not a subset of c.
    -- Since b is not a subset of c and a is not a subset of b,
    -- it follows that a is not a subset of c.
    apply set.subset_trans (set.subset_trans ha hb) ncb,
  },
  { -- Proof for ¬(c, a) ∈ relation_D
    intros h,
    apply ncb,
    apply set.subset_trans (set.subset_trans hb h) ha,
  }
