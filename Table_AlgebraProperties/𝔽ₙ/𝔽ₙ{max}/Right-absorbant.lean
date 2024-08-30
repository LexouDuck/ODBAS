import Mathlib.Data.Set.Basic 
import Mathlib.Order.Lattice 

open Set

-- Define a function to find the smallest element of a non-empty set S
def minElement (S : Set ℝ) [Nonempty S] : ℝ :=
  Inf S

-- Prove that the smallest element is absorbent
lemma min_is_absorbent (S : Set ℝ) [Nonempty S] :
  absorbent (minElement S) S :=
begin
  -- Let `a` be the smallest element of `S`
  let a := minElement S,

  -- Show that `a` is absorbent
  intro z,
  intro hz,
  -- By definition of `a` being the Inf, we have `a ≤ z`
  have h_le : a ≤ z, from inf_le hz,
  -- The `max` function will always yield `z` since `a ≤ z`
  exact max_eq_right h_le,
end
