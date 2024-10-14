import Mathlib.Data.Bool.Basic 

-- Define the Boolean set 𝔹
def B : Type := Bool

-- Define the relation ○ on 𝔹 as {⊤}, i.e., it holds only for (⊤, ⊤)
def rel (a b : B) : Prop := a = true ∧ b = true

-- Prove the transitivity of the relation rel
theorem transitive_rel : ∀ (a b c : B), rel a b → rel b c → rel a c := 
  fun a b c hab hbc =>
    ⟨hab.1, hbc.2⟩  -- Use the relation's components for both a and c.
