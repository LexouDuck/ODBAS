variables {α : Type*}

-- A relation on α is a subset of the Cartesian product α × α
def relation (α : Type*) := α → α → Prop

-- We now state the theorem:
theorem subset_of_universal_relation (S : set α) (r : relation α) :
  ∀ (a b c d : α), (a ∈ S) → (b ∈ S) → (c ∈ S) → (d ∈ S) →
  (∀ (p q : α), r p q → p ∈ S ∧ q ∈ S) → (∀ (p q : α), r p q → (p, q) ∈ S × S) :=
begin
  intros a b c d ha hb hc hd hr,
  intros p q rpq,
  -- By assumption `hr`, if `r p q` then `p ∈ S` and `q ∈ S`.
  specialize hr p q rpq,
  -- Hence `(p, q) ∈ S × S` by definition of `set.prod`.
  exact set.mem_prod.mpr hr,
end
\import Mathlib.Data.Set.Basic

variables {α : Type*}  -- Let α be an arbitrary type representing the elements of our set S.

-- A relation on α is a subset of the Cartesian product α × α
def relation (α : Type*) := α → α → Prop

-- We now state the theorem:
theorem subset_of_universal_relation (S : Set α) (r : relation α) :
  ∀ (a b c d : α), (a ∈ S) → (b ∈ S) → (c ∈ S) → (d ∈ S) →
  (∀ (p q : α), r p q → p ∈ S ∧ q ∈ S) → (∀ (p q : α), r p q → (p, q) ∈ S ×ˢ S) := by
  intros a b c d ha hb hc hd hr
  intros p q rpq
  -- By assumption `hr`, if `r p q` then `p ∈ S` and `q ∈ S`.
  specialize hr p q rpq
  -- Hence `(p, q) ∈ S × S` by definition of `Set.prod`.
  exact Set.mem_prod.mpr hr

end
