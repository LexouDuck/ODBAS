-- Define a universe `𝔻` as a type.
universe u

-- Assume `𝔻` is a type representing a set.
variable (𝔻 : Type u)

-- Reflexivity of the subset relation `⊆`.
theorem subset_reflexive {S : Set 𝔻} : ∀ (a : Set 𝔻), a ⊆ a :=
begin
  -- Take an arbitrary element `a`.
  intro a,
  
  -- Unfold the definition of subset.
  unfold has_subset.subset,
  
  -- To show `a ⊆ a`, we need to show that for all `x`, if `x ∈ a`, then `x ∈ a`.
  intro x,
  
  -- This is trivially true since if `x ∈ a`, then `x ∈ a`.
  assume h : x ∈ a,
  exact h,
end

irreflexive

def myset (α : Type) := set α

-- Reflexivity of subset relation on sets.
theorem subset_reflexive {α : Type} (a : myset α) : a ⊆ a :=
begin
  -- To prove a ⊆ a, we need to show that for any element x, if x ∈ a, then x ∈ a.
  intros x h,
  -- This is trivial because x ∈ a is already given as the assumption h.
  exact h,
end
