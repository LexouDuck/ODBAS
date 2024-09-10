import data.set.basic

-- Define a set S
variables {S : Type} (s : set S)

-- Define an endorelation on S
def endorelation (R : set (S × S)) : Prop :=
  ∀ (a b : S), (a, b) ∈ R → a = b

-- Define an example endorelation which is co-reflexive
def example_endorelation : set (S × S) :=
  { (a, a) | a ∈ s }

-- Prove that the example_endorelation is co-reflexive
lemma example_endorelation_co_reflexive : endorelation example_endorelation :=
begin
  intros a b hab,
  -- Since hab ∈ example_endorelation, it means (a, b) ∈ example_endorelation
  -- Thus, a and b must be the same
  exact set.mem_set_of_eq.mp hab,
end
