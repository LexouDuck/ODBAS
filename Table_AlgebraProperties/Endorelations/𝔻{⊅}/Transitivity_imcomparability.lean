import Mathlib.SetTheory.Basic
import Mathlib.Order.Basic

-- Define the set D
variable {D : Type}

-- Define the relation ⊅ (not a subset)
def not_subset (a b : D) : Prop :=
  ¬ (a ≤ b)  -- Assuming ≤ is the subset relation; adjust as necessary

-- Prove the property ¬(a ⊅ b) ∧ ¬(b ⊅ c) → ¬(a ⊅ c)
theorem incomparability_transitivity
  (a b c : D) 
  (h1 : not_subset a b) 
  (h2 : not_subset b c) : 
  not_subset a c :=
begin
  -- Use the definition of not_subset to rewrite the goals
  unfold not_subset at *,
  -- Show that ¬(a ≤ c) follows from ¬(a ≤ b) and ¬(b ≤ c)
  intro h,
  apply h1,
  -- Contradiction should be handled here
  -- Use h2 to reach the conclusion
  apply h2,
  -- Finish the proof by applying logic
  exact h,
end
