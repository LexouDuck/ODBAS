import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Lattice

-- Define the set D
variable {D : Type} [DecidableEq D]

-- Define the right-euclidean property for a binary relation
def rightEuclidean (R : D → D → Prop) : Prop :=
  ∀ (a b c : D), R a b ∧ R a c → R b c

-- Define an example set D and a specific relation R
def exampleSet : Set D :=
  {1, 2, 3}

-- Example of a right-euclidean relation on D
def exampleRelation (a b : D) : Prop :=
  a = b

-- Prove that exampleRelation is right-euclidean
example : rightEuclidean exampleRelation :=
begin
  intros a b c h,
  cases h with hab hac,
  -- Since exampleRelation is equality, if a = b and a = c, then b = c.
  exact eq.trans hab hac,
end

-- A specific case where right-euclidean property does not hold
def subsetRelation (a b : Set D) : Prop :=
  a ⊆ b

-- Prove that subsetRelation is not right-euclidean
example : ¬ rightEuclidean subsetRelation :=
begin
  intro h,
  have := h {1, 2} {1} {2},
  split,
  { exact subsetOfSubset {1, 2} {1} },
  { exact subsetOfSubset {1, 2} {2} },
  -- Here {1} ⊆ {2} does not hold, contradicting right-euclidean property
  exact not_subset_of_empty (not_subset_empty (subsetOfSubset {1} {2})),
end
