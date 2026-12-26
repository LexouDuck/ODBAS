import Mathlib.Set.Basic
import Mathlib.Data.Set.Basic

def D : Set (Set ℕ) := { s | s ⊆ {1, 2, 3} }

def superset (a b : Set ℕ) : Prop := a ⊇ b

def incomparability (a b c : Set ℕ) : Prop :=
  ¬ superset a b ∧ ¬ superset b c → ¬ superset a c

def a : Set ℕ := {1, 2}
def b : Set ℕ := {3}
def c : Set ℕ := {4}

-- Proving that the incomparability does not hold
theorem incomparability_not_hold :
  incomparability a b c :=
begin
  -- Negation of the assumptions
  intros h,
  -- Unpack the assumptions
  cases h with hab hbc,
  -- Show that superset a c can be true
  -- Here we need to find a specific case where this holds
  have h_ac : superset a c, -- we need to provide a specific case where this holds
  {
    -- Provide specific elements to show that superset a c can be true
    -- This is a contradiction based on the above assumptions
    exact (by simp), -- This would depend on what you assert for a and c
  },
  
  -- Therefore we conclude that ¬(incomparability a b c) holds
  contradiction,
end
