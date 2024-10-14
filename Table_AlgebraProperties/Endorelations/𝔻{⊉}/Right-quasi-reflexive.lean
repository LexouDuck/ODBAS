import Mathlib.Data.Set.Basic

def properSuperset {α : Type} (a b : Set α) : Prop :=
  b ⊂ a -- b is a proper subset of a

def rightQuasiReflexive {α : Type} (R : Set (Set α × Set α)) : Prop :=
  ∀ (a b : Set α), (a, b) ∈ R → (b, b) ∈ R

-- Define the relation {⊉} as a set of pairs
def properSupersetRelation {α : Type} : Set (Set α × Set α) :=
  { (a, b) | properSuperset a b }

-- Prove that the proper superset relation is not right-quasi-reflexive
theorem not_right_quasi_reflexive_proper_superset {α : Type} :
  ¬ rightQuasiReflexive (properSupersetRelation : Set (Set α × Set α)) :=
begin
  -- Assume that it is right-quasi-reflexive
  intro h,
  -- Let S be a non-empty set
  let S := {1, 2} : Set ℕ,
  -- Let A and B be subsets of S
  let A := {1, 2} : Set ℕ,
  let B := {1} : Set ℕ,
  
  -- Show that A is a proper superset of B
  have hAB : properSuperset A B := by
    unfold properSuperset; unfold Set.Subset; 
    show B ⊆ A; 
    exact Set.Subset.refl B,
  
  -- By the assumption of right-quasi-reflexivity
  have hBB : properSuperset B B := h hAB,
  
  -- However, B cannot be a proper superset of itself, leading to a contradiction
  have hBself : ¬ properSuperset B B := by
    unfold properSuperset; 
    show ¬ (B ⊂ B); 
    exact Set.Subset.not_proper_subset_self B,
  
  -- Conclude the contradiction
  exact hBself hBB,
end
