import Std.Data.Set.Basic

-- Define a type S
variable {S : Type}

-- Define the relation ⊅ on sets of type S
def not_subset (A B : Set S) : Prop :=
  ¬ (A ⊆ B)

-- Define what it means for a relation to be reflexive
def reflexive (r : Set (Set S × Set S)) : Prop :=
  ∀ (A : Set S), (A, A) ∈ r

-- Define the specific relation ⊅ on sets of type S
def not_subset_relation : Set (Set S × Set S) :=
  { (A, B) | not_subset A B }

-- Prove that the relation ⊅ is not reflexive
theorem not_subset_relation_not_reflexive : ¬ reflexive not_subset_relation :=
begin
  -- Assume for contradiction that not_subset_relation is reflexive
  intro h,
  -- We need to show that such an assumption leads to a contradiction
  -- Consider a specific set, e.g., the empty set
  let A : Set S := ∅,
  -- By reflexivity, (A, A) should be in the relation
  have h_AA : (A, A) ∈ not_subset_relation,
  { exact h A },
  -- However, A is always a subset of itself, so (A, A) cannot be in the relation
  have h_subset : A ⊆ A := Set.subset.refl A,
  -- This contradicts the fact that (A, A) should be in the relation if the relation is reflexive
  exact not_subset_iff_subset.mp h_AA h_subset,
end
