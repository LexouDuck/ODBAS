import Mathlib.Data.Bool.Basic

-- Define the relation R as the relation {⊥} on the Boolean type
def R (a b : Bool) : Prop := a = false ∧ b = false

-- Prove the left-uniqueness property
theorem left_unique {a b c : Bool} (hab : R a b) (hac : R a c) : b = c :=
  let ⟨ha, hb⟩ := hab
  let ⟨hc, hd⟩ := hac
  Bool.noConfusion hb hd

-- Prove the right-uniqueness property
theorem right_unique {a b c : Bool} (hba : R b a) (hca : R c a) : b = c :=
  let ⟨hb, ha⟩ := hba
  let ⟨hc, hd⟩ := hca
  Bool.noConfusion hb hc

-- Example usage of the theorems
example : ∀ (x y z : Bool), R x y → R x z → y = z :=
  λ x y z hxy hxz => left_unique hxy hxz
z
example : ∀ (x y z : Bool), R y x → R z x → y = z :=
  λ x y z hyx hzx => right_unique hyx hzx
