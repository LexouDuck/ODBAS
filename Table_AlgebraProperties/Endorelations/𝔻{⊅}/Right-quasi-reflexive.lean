import Mathlib.SetTheory.Basic

-- Define a set D (you can use any set you like)
def D : Type := ℕ  -- For example, let D be the natural numbers

-- Define a binary relation on D (an endorelation)
def rel (a b : D) : Prop := 
  -- Example relation: a relation where only (1,2) and (2,2) are in the relation
  (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 2)

-- Define right-quasi-reflexivity
def right_quasi_reflexive (R : D → D → Prop) : Prop :=
  ∀ (a b : D), R a b → R b b

-- Prove that the defined relation is right-quasi-reflexive
example : right_quasi_reflexive rel :=
begin
  intros a b hab,
  cases hab,
  -- Case 1: a = 1 and b = 2
  cases hab with ha hb,
  have hbb : rel b b, from or.inr ⟨hb, hb⟩,
  exact hbb,

  -- Case 2: a = 2 and b = 2
  cases hab with ha hb,
  have hbb : rel b b, from or.inr ⟨hb, hb⟩,
  exact hbb,
end
