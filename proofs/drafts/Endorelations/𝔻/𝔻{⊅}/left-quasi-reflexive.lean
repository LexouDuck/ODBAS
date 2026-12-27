import Mathlib.Data.Set.Basic

-- Define the set D (can be any set, here we'll use a placeholder)
def D : Type := ℕ -- For example, let's take D as the natural numbers

-- Define a binary relation ○ on D
def rel (a b : D) : Prop := a ≤ b -- Example relation, can be changed as needed

-- Define left-quasi-reflexivity
def left_quasi_reflexive (R : D → D → Prop) : Prop :=
  ∀ (a b : D), R a b → R a a

-- Prove that the relation ≤ is left-quasi-reflexive
theorem le_left_quasi_reflexive : left_quasi_reflexive (≤) :=
begin
  -- Prove that the relation ≤ is left-quasi-reflexive
  intros a b h,
  -- Given a ≤ b, we need to show a ≤ a
  exact le_refl a,
end
