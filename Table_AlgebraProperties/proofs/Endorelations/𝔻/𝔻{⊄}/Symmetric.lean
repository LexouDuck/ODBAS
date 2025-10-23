import Mathlib

-- Define the set S and an endorelation ○ on S
variables {S : Type} (○ : S → S → Prop)

-- Define what it means for a relation to be symmetric
def is_symmetric (R : S → S → Prop) : Prop :=
  ∀ a b : S, R a b → R b a

-- Define the subset relation as an endorelation
def subset_relation (S : Type) (A B : Set S) : Prop :=
  ∀ x : S, x ∈ A → x ∈ B

-- Check if the subset relation is symmetric
theorem subset_relation_symmetric (S : Type) (A B : Set S) :
  subset_relation S A B → subset_relation S B A :=
begin
  -- Let’s assume that the subset relation holds from A to B
  intro h,
  -- We need to show that the subset relation holds from B to A
  intros x hx,
  -- Since A ⊆ B, we need to prove that if x ∈ B then x ∈ A
  apply h,
  -- Apply the assumption that x ∈ B
  exact hx,
end
