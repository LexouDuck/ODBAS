import Mathlib.Logic.Basic

variable {S : Type}  -- S is a type

def relation (a b : S) : Prop :=

def quasiReflexive (a b : S) : Prop :=
  relation a b → (relation a a ∧ relation b b)

-- Prove that a reflexive relation is quasi-reflexive
theorem reflexive_is_quasi_reflexive (a b : S) (r : S → S → Prop) :
  (∀ x : S, r x x) → quasiReflexive a b :=
begin
  intros reflexive r_ab,
  split,
  { exact reflexive a, },  -- Show r a a holds
  { exact reflexive b, },  -- Show r b b holds
end


-- Let's consider r to be a reflexive relation
variable (r : S → S → Prop)
example (a b : S) (h : ∀ x : S, r x x) :
  quasiReflexive a b :=
  reflexive_is_quasi_reflexive a b r h

end
