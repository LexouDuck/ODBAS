import Mathlib.Data.Bool.Basic

-- Define the Boolean set B = {⊤, ⊥}
def B : Type := Bool

def rel (a b : B) : Prop := a = b  -- In this case, we define it as equality

-- Quasi-reflexivity property: (a ○ b) → (a ○ a)
def quasi_reflexive (rel : B → B → Prop) : Prop :=
  ∀ a b : B, rel a b → rel a a

-- Proof that quasi-reflexivity holds for {⊤}
example : quasi_reflexive rel := 
  -- Assume arbitrary elements a and b in B
  fun a b hab => 
  -- We need to show that (a ○ a) holds
  -- By the definition of the relation rel, it holds trivially since rel a a = (a = a)
  rfl  -- reflexivity of equality

def non_reflexive_rel (a b : B) : Prop :=
  a = true ∧ b = false  -- Relation from ⊤ (true) to ⊥ (false), but not from ⊤ to ⊤

example : ¬ quasi_reflexive non_reflexive_rel :=
  -- To show that quasi-reflexivity fails, we need to find a counterexample
  fun h => 
    -- Let a = ⊤ (true) and b = ⊥ (false), and we assume rel ⊤ ⊥ holds
    have hab := h true false ⟨rfl, rfl⟩, -- This uses the definition of non_reflexive_rel
    -- The goal is to prove rel ⊤ ⊤, which is not true, and leads to contradiction
    hab
