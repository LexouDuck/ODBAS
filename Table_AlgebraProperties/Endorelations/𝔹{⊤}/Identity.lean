import Mathlib.Data.Set.Basic 
import Mathlib.Init.Data.Bool.Basic 

-- Define the identity relation on a type
def identity_rel {α : Type} (a b : α) : Prop := a = b

-- Set 𝔹 as the type `Bool`, which is the set {true, false}
def B := Bool

-- Prove that the identity relation holds on the elements of 𝔹
example : ∀ (a b : B), (identity_rel a b) ↔ (a = b) := 
begin
  intros a b,
  unfold identity_rel,  -- Expand the definition of the identity relation
  -- The proof is straightforward, as identity_rel is defined as equality
  exact Iff.rfl,  -- Reflexivity of if and only if (a = b ↔ a = b)
end
