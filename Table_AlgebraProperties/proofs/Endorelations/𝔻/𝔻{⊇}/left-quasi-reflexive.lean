import data.set.basic

-- Define the set 𝔻 as a type
variables {D : Type}  -- Define a type D which will represent the set 𝔻

-- Define the superset relation
def superset (a b : D) : Prop := a ⊇ b  -- Superset relation

-- Prove left-quasi-reflexivity
theorem left_quasi_reflexive (a b : D) : (superset a b) → (superset a a) :=
begin
  intro h,  -- Assume a ⊇ b
  -- We need to prove a ⊇ a
  exact subset.refl a,  -- Any set is a superset of itself
end
