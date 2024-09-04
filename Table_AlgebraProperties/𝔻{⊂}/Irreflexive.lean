import Mathlib.Data.Set.Basic

-- Example to show subset inclusion is reflexive
-- Let `S` be a type and `a` be an element of `S`
-- We need to show that `a ⊆ a` is true for all elements `a` in `S`

example {S : Type*} (a : Set S) : a ⊆ a := by
  -- The definition of subset inclusion means that every set `a` is a subset of itself
  exact Subset.refl a

example {S : Type*} (a : Set S) : ¬(a ⊆ a) := by
  -- We need to use a proof by contradiction here.
  -- We know from the reflexivity proof that `a ⊆ a` always holds,
  -- so assuming `¬(a ⊆ a)` will lead to a contradiction.
  intro h
  -- Apply the reflexivity result to show that `a ⊆ a` must be true
  exact Subset.refl a
  -- Hence, `¬(a ⊆ a)` is false
  exact h

end
