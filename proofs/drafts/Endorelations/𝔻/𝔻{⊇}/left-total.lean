import Mathlib.SetTheory

-- Define a set `𝔻`
variable {D : Set (Set ℕ)}

-- Define the superset relation on `D`
def superset (a b : Set ℕ) : Prop :=
  a ⊇ b

-- Prove left-totality for the superset relation on the set `𝔻`
theorem left_total_superset (D : Set (Set ℕ)) :
  ∀ a ∈ D, ∃ x ∈ D, superset a x :=
begin
  -- Suppose we have an element `a` in the set `D`
  intros a ha,
  
  -- We need to find an element `x` in `D` such that `a ⊇ x`
  use a,
  
  -- Show that `x` (which is `a` itself) is in `D` and `a ⊇ x`
  split,
  -- `x` is `a`, so `x ∈ D` follows from `a ∈ D`
  exact ha,
  
  -- `a ⊇ x` where `x` is `a` itself
  exact subset.refl a,
end
