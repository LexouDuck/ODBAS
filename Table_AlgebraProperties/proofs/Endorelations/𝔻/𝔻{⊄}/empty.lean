import Mathlib.Set.Basic

variable {S : Type} -- S is a type

def binary_relation (○ : S → S → Prop) : Prop :=
  ∀ (a b : S), ○ a b → Prop

def not_related (a b : S) (○ : S → S → Prop) : Prop :=
  ¬ (○ a b)

-- For any set S, and any binary relation ○, and any elements a, b, c, d in S,

theorem example_property (a b : S) (○ : S → S → Prop) : 
  not_related a b ○ :=
  by {
    -- proof of the property (if needed)
  }

-- Assume the property that (a, b) is not in the relation
example : not_related a b ○ :=
  by {
    -- Prove or assume that (a, b) is not related by ○
  }

end
