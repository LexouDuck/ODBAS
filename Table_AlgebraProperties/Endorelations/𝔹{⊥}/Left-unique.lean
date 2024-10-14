import Mathlib.Data.Bool.Basic 
import Mathlib.Logic.Equiv.Basic


def Bool : Type := { b : Prop // b ∨ ¬b }

namespace Bool

-- Defining the relation {⊥}
def relation_both : Bool → Bool → Prop
| ⟨false, _⟩, ⟨false, _⟩ => true -- (⊥, ⊥) is true
| _, _ => false -- Other combinations are false

-- Proving left uniqueness for the relation {⊥}
theorem left_unique {a c : Bool} (b : Bool) :
  relation_both a b → relation_both c b → a = c :=
begin
  -- Case analysis on the value of `b`
  cases b with b_val b_prop,
  { -- When b_val is false (b = ⊥)
    cases a with a_val a_prop,
    { -- When a_val is also false (a = ⊥)
      cases c with c_val c_prop,
      { -- When c_val is also false (c = ⊥)
        refl, -- a = c, since both are ⊥
      },
      { -- c cannot be true
        exfalso, -- leads to contradiction
        exact c_prop,
      },
    },
    { -- a cannot be true
      exfalso, -- leads to contradiction
      exact a_prop,
    },
  },
  { -- If b is not false (b = ⊤), the relation is false, so we are done
    exact false.elim (relation_both_iff_false.mpr (λ _, b_prop)),
  },
end

end Bool
