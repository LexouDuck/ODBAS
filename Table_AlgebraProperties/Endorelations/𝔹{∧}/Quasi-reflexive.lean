import Mathlib.Data.Bool.Basic
import Mathlib.Data.Set.Basic

-- Define the set of Booleans
def BoolSet : Type := Bool

-- Define the relation {⊥} as a set
def botRelation : Set (BoolSet × BoolSet) := {(false, false)}

-- Define the quasi-reflexivity property
def quasiReflexive {S : Type} (R : Set (S × S)) : Prop :=
  ∀ a b : S, (a, b) ∈ R → (a, a) ∈ R ∧ (b, b) ∈ R

-- Prove that the relation {⊥} is quasi-reflexive
theorem botRelation_quasi_reflexive : quasiReflexive botRelation :=
begin
  intros a b hab,
  -- We can use the fact that (false, false) is in the relation
  cases a; cases b; simp at hab,
  -- Since the only pair in the relation is (false, false)
  { exact hab },
  { contradiction },  -- If b = true, it cannot be in the relation
  { contradiction },  -- If a = true, it cannot be in the relation
  { exact hab },  -- If both are false, we can conclude the proof
end
