import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Lattice

-- Define the quasi-transitivity property
def quasi_transitive (S : Type*) (R : Set (S × S)) : Prop :=
  ∀ (a b c : S), (a, b) ∈ R → (b, c) ∈ R → ¬(b, a) ∈ R → ¬(c, b) ∈ R → ((a, c) ∈ R ∧ ¬(c, a) ∈ R)

-- Define the set 𝔻 and relation ⊅
def D : Type := Set ℕ -- Set of subsets of ℕ

-- Define the relation ⊅ as "not a superset"
def not_superset (a b : Set ℕ) : Prop :=
  ¬ (a ⊆ b)

-- Define the relation ⊅ as a set of pairs
def relation_D : Set ((Set ℕ) × (Set ℕ)) :=
  { (a, b) | not_superset a b }

-- Define the quasi-transitivity for the specific set D and relation
theorem quasi_transitivity_D : quasi_transitive (Set ℕ) relation_D :=
begin
  intros a b c hab hbc nab ncb,
  split,
  { -- Proof for (a, c) ∈ relation_D
    intro h,
    apply ncb,
    apply set.subset_trans (set.subset_trans hab hbc),
    exact h,
  },
  { -- Proof for ¬(c, a) ∈ relation_D
    intro h,
    apply ncb,
    apply set.subset_trans (set.subset_trans hbc hab),
    exact h,
  }
end
