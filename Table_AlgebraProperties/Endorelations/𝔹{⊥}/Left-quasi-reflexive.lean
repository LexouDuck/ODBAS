import Mathlib.Data.Bool

-- Define the Boolean type
def B : Type := Bool

-- Define the relation ⊥ (which corresponds to the pair (⊥, ⊥))
def bot_relation : B → B → Prop
| b₁, b₂ => b₁ = false ∧ b₂ = false -- Only (⊥, ⊥) holds

-- Prove that the relation is left-quasi-reflexive
theorem left_quasi_reflexive_bot_relation : 
  ∀ (a : B), bot_relation a a :=
begin
  intros a,
  cases a;  -- Consider the cases for `a`
  { -- Case a = ⊥
    simp [bot_relation], -- Simplify to show ⊥ holds
    exact ⟨rfl, rfl⟩, -- Proving that (⊥, ⊥) holds
  },
  { -- Case a = ⊤
    simp [bot_relation], -- Simplify the condition
    exfalso, -- A contradiction case
    exact false.elim rfl, -- This leads to a contradiction since a cannot be ⊥
  },
end
