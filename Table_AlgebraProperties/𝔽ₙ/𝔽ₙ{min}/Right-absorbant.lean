import Mathlib.Data.Nat.Basic -- Import basic natural number operations
import Mathlib.Data.Set.Basic -- Import basic set operations

-- Define the set of natural numbers less than n
def F (n : ℕ) : Set ℕ := {x | x < n}

-- Prove the existence of an element z in F(n) such that min(a, z) = z for all a in F(n)
theorem exists_min_element (n : ℕ) (hn : n > 1) : ∃ z ∈ F n, ∀ a ∈ F n, min a z = z :=
begin
  -- Consider the smallest element in the set F(n)
  let z := 0,
  -- Show that this z is in F(n)
  have h1 : z ∈ F n := by { simp [F], exact Nat.zero_lt_of_le (Nat.zero_le n) },
  -- Show that for all a in F(n), min(a, z) = z
  have h2 : ∀ a ∈ F n, min a z = z,
  { intros a ha,
    simp [F] at ha,
    -- Since z = 0 and a is non-negative, min(a, 0) = 0
    exact min_eq_right (Nat.zero_le a) },
  -- Combine these results to conclude the theorem
  use [z, h1],
  exact h2,
end
