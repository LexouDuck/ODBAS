import Mathlib.Data.Set.Basic

-- Define an endorelation on a set S
def Endorelation (S : Set α) := Set (α × α)

-- Define right-quasi-reflexivity
def rightQuasiReflexive (S : Set α) (R : Endorelation S) : Prop :=
  ∀ (a b : α), (a, b) ∈ R → (b, b) ∈ R

-- Example: Define a reflexive relation
def reflexiveRelation (S : Set α) : Endorelation S :=
  Set.Image (fun a : α => (a, a)) S

-- Check that reflexive relation is right-quasi-reflexive
lemma reflexiveRelation_rightQuasiReflexive (S : Set α) :
  rightQuasiReflexive S (reflexiveRelation S) :=
begin
  intros a b hab,
  simp only [reflexiveRelation, Set.mem_image] at *,
  exact ⟨a, rfl⟩,
end
