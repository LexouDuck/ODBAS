import Mathlib.Data.Set.Basic

variable {S : Type} [Setoid S]

-- Define a relation ○ on the set S
def relation (S : Type) := S → S → Prop

def universal_relation (S : Type) : relation S :=
  fun a b => true

theorem universal_relation_includes_all_pairs (S : Type) (a b : S) :
  (universal_relation S) a b :=
  by simp [universal_relation]

-- Define a predicate for a relation being universal
def is_universal (R : relation S) : Prop :=
  ∀ (a b : S), R a b

theorem universal_relation_is_universal : is_universal (universal_relation S) :=
  by simp [is_universal, universal_relation]

example (a b : S) : (universal_relation S) a b :=
  universal_relation_includes_all_pairs S a b

-- Show the proof that if a relation includes all pairs, it is universal
theorem relation_includes_all_pairs_iff_universal (R : relation S) :
  (∀ (a b : S), R a b) ↔ is_universal R :=
  by simp [is_universal]

end
