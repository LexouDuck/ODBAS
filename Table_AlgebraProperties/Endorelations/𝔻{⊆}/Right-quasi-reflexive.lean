import Mathlib.Data.Set.Basic
import Mathlib.Logic.Basic

def D : Type := ℕ  -- You can replace this with a more specific type as needed

-- Define the subset relation on D
def subset (a b : D) : Prop := a ≤ b 

-- Prove that subset is right-quasi-reflexive
theorem right_quasi_reflexive (a b : D) : subset a b → subset b b :=
begin
  -- Suppose `a` is a subset of `b`
  intro h,
  
  -- We need to show that `b` is a subset of itself
  -- Since `≤` is reflexive, `b ≤ b` holds for any `b`
  exact le_refl b,  -- Use the reflexivity of `≤` to conclude that `b ≤ b`
end
