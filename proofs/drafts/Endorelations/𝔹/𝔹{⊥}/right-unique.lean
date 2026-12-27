import Mathlib.Data.Bool.Basic

-- Define the relation R for { ⊥ }
def R : Set (Bool × Bool) := {(false, false)}

-- Prove the right-uniqueness property
theorem right_unique (a b c : Bool) :
  (R.contains (a, b) ∧ R.contains (a, c)) → (b = c) :=
begin
  rintro ⟨h1, h2⟩,
  -- Since R only relates (false, false), we check if a is false
  cases a; simp at h1 h2,
  { -- Case where a = false
    exact (h1.1, h2.1),  -- Both must be false
  },
  { -- Case where a = true
    exfalso,
    -- a cannot be true since R does not contain (true, b) or (true, c)
    cases h1; cases h2; contradiction,
  }
end

-- Example test case where both b and c are false
example : right_unique false false false (by simp) :=
right_unique false false false ⟨by simp, by simp⟩

-- Invalid case to show right uniqueness fails when b and c differ
example : ¬right_unique false false true :=
begin
  intro h,
  -- This should not be valid since b and c are different
  cases h with hb hc,
  -- Here, hb and hc should both be `false`, leading to a contradiction.
  -- Since right_unique only holds when both b and c are false, we have:
  exact false.elim (hb ▸ hc),
end
