import data.set.basic

-- Define the type for the set
variable (S : Type) [fintype S]

-- Define the relation as a set of pairs (a, b) in S × S
def my_relation : set (S × S) := 
  {(a, b) | a ≠ b}

-- Check if the relation is irreflexive
lemma my_relation_irreflexive : ∀ (a : S), (a, a) ∉ my_relation :=
begin
  intros a,
  simp [my_relation],
  exact ne_of_eq_of_ne rfl (by refl), -- This uses the fact that (a, a) ∉ {(a, b) | a ≠ b}
end
