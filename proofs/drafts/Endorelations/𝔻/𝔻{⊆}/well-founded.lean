import Mathlib.SetTheory.Set
import Mathlib.Data.Set.Basic

-- Define what it means for a relation to be well-founded
def well_founded {α : Type*} (r : α → α → Prop) : Prop :=
∀ (S : Set α), (S.nonempty) → (∃ (m : α) (h : m ∈ S) ∀ (n : α), n ∈ S → r m n)

-- Prove that the subset relation on the set of all sets is well-founded
example (D : Set (Set α)) : well_founded (λ A B : Set α, A ⊆ B) :=
begin
  -- We need to prove that for any non-empty subset of `D`, there is a minimal element with respect to `⊆`
  intros S hS,
  -- Apply the well-known fact that in the set of all sets, subset relation is well-founded
  obtain ⟨m, hm, hmin⟩ := Set.exists_minimal_of_nonempty_subset hS,
  exact ⟨m, hm, λ n hn, hmin n hn⟩,
end
