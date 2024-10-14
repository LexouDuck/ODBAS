import Mathlib.Data.Set.Basic
import Mathlib.Logic.Basic

-- Define the relation where only (false, false) is related (equivalent to {⊥} relation)
def rel_ff : Bool → Bool → Prop
| false, false => True   -- false (⊥) related to false (⊥)
| _, _         => False  -- All other pairs are unrelated

-- Prove that the relation holds only for (false, false)
example : rel_ff false false := trivial
example : ¬ rel_ff false true := by simp [rel_ff]
example : ¬ rel_ff true false := by simp [rel_ff]
example : ¬ rel_ff true true := by simp [rel_ff]

-- Prove that the relation is not universal (it does not hold for all (a, b) in Bool)
theorem not_universal_rel_ff : ¬ ∀ a b : Bool, rel_ff a b := by
  intro h
  have h1 : rel_ff true true := h true true
  simp [rel_ff] at h1  -- This leads to a contradiction since rel_ff true true is False
