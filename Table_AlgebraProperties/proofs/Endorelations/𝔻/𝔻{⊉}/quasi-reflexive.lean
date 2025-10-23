import data.set.basic

def D : Set (Set ℕ) := {s : Set ℕ | s.nonempty}

def proper_superset (a b : Set ℕ) : Prop :=
  a ⊇ b ∧ a ≠ b

-- Prove that quasi-reflexivity does not hold for the proper superset relation
theorem quasi_reflexivity_proper_superset {a b : Set ℕ} 
  (h : proper_superset a b) : ¬ (proper_superset a a) ∧ ¬ (proper_superset b b) :=
begin
  -- unpack the hypothesis h
  cases h with ha hb,
  -- We know a ⊇ b and a ≠ b
  split,
  { intro h_a, 
    -- Since h_a states that a is a proper superset of itself, it must satisfy a ≠ a, which is a contradiction
    cases h_a with ha_incl ha_neq,
    exact ha_neq rfl, -- this leads to a contradiction
  },
  { intro h_b,
    -- Similarly, the same logic applies for b
    cases h_b with hb_incl hb_neq,
    exact hb_neq rfl, -- this also leads to a contradiction
  }
end
