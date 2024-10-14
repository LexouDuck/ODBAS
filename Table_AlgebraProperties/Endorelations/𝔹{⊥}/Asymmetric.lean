import Mathlib.Data.Bool.Basic

def B : Set Bool := { false, true }

def R : Set (Bool × Bool) := {(false, false)} -- The relation {⊥}

def is_asymmetric (R : Set (Bool × Bool)) : Prop :=
  ∀ (a b : Bool), (a, b) ∈ R → ¬(b, a) ∈ R


theorem R_not_asymmetric : ¬ is_asymmetric R := 
begin
  -- Assume R is asymmetric
  unfold is_asymmetric,
  -- We will show that this assumption leads to a contradiction
  intros a b h, -- Assume (a, b) ∈ R


  cases a,
  { -- Case when a = false
    cases b,
    { -- Case when b = false
      -- We have (false, false) ∈ R
      exact h, -- This leads to a contradiction since it cannot satisfy ¬(false, false) ∈ R
    },
    { -- Case when b = true (not possible since R only contains (false, false))
      exfalso,
      exact false.elim h, -- No (false, true) exists in R
    }
  },
  { -- Case when a = true (not possible since R only contains (false, false))
    cases b,
    { -- Case when b = false (not possible since R only contains (false, false))
      exfalso,
      exact false.elim h, -- No (true, false) exists in R
    },
    { -- Case when b = true (not possible since R only contains (false, false))
      exfalso,
      exact false.elim h, -- No (true, true) exists in R
    }
  }
end
