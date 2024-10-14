import Mathlib.Data.Bool.Basic 
import Mathlib.SetTheory.Basics  


def B : Type := Bool  -- Use Lean's built-in Bool type

-- Define the relation R = {(⊤, ⊤)}
def R : B → B → Prop :=
  λ a b, a = true ∧ b = true

-- Prove the symmetry property
theorem R_symmetry (a b : B) : R a b → R b a :=
begin
  -- Suppose R a b holds
  intro h,
  -- Extract the information from the hypothesis
  cases h with ha hb,
  -- Show that R b a holds
  split; assumption,
end

-- Example usage
example : R true true := by simp [R]  -- This will show that R true true holds
example (h : R true true) : R true true :=
  R_symmetry _ _ h  -- Using the symmetry theorem

