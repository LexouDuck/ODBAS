import Mathlib.Data.Bool.Basic
import Mathlib.Logic.Function.Basic

-- Define the Boolean set
def BoolSet : Set Bool := {true, false}

-- Define the relation {⊥} (the relation with only the pair (false, false))
def relation : Set (Bool × Bool) := {(false, false)}

-- Proving the transitive property for the relation {⊥}
theorem transitivity_of_bot_relation (a b c : Bool) :
  (a, b) ∈ relation → (b, c) ∈ relation → (a, c) ∈ relation := 
begin
  intro h1,
  intro h2,
  cases a,
  case false {
    -- When a = false
    cases b,
    case false {
      -- When b = false
      cases c,
      case false {
        -- When c = false
        -- All are false, hence (false, false) ∈ relation
        exact ⟨false, false⟩,
      }
      case true {
        -- If c is true, then (false, true) ∉ relation
        exfalso,
        exact (h2.left).ne (by simp),
      }
    }
    case true {
      -- If b is true, then (true, false) ∉ relation
      exfalso,
      exact (h1.left).ne (by simp),
    }
  }
  case true {
    -- If a is true, then (true, b) ∉ relation
    exfalso,
    exact (h1.left).ne (by simp),
  }
end
