import data.set.basic

-- Define the set 𝔻 and the subset relation ⊇
variables {D : Type} (S : set D) (a b : D)

-- Define the subset relation ⊇
def superset (a b : D) : Prop := a ⊇ b

-- Prove the property of quasi-reflexivity for ⊇
theorem quasi_reflexivity_of_superset : (superset a b) → (superset a a) ∧ (superset b b) :=
begin
  -- Assume the relation holds
  intro h,
  -- We need to show that a ⊇ a and b ⊇ b
  split,
  -- Show that a ⊇ a
  exact le_refl a,
  -- Show that b ⊇ b
  exact le_refl b,
end
