import Mathlib.Data.Bool.Basic
import Mathlib.Logic.Equiv.Basic

-- Define the Boolean set
def B : Type := Bool

-- Define the relation (only bot is related to bot)
def R : B → B → Prop
| b1, b2 => b1 = false ∧ b2 = false  -- this represents the relation {⊥}

-- Now we will prove that R is right-quasi-reflexive
theorem right_quasi_reflexive (a b : B) (h : R a b) : R b b :=
begin
  -- unpack the hypothesis
  cases h with ha hb,
  -- we have a = false and b = false
  subst ha,  -- substitute a with false
  subst hb,  -- substitute b with false
  -- Now we need to show R false false holds
  exact ⟨rfl, rfl⟩,  -- true because R(false, false) is true
end

-- To show that this holds for all a, b in B, we can use the following lemma
theorem R_right_quasi_reflexive : ∀ (a b : B), R a b → R b b :=
begin
  intros a b hab,
  exact right_quasi_reflexive a b hab,
end
