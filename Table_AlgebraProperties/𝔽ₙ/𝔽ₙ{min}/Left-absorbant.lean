import Mathlib.Data.Nat.Basic
import Mathlib.Data.Set.Basic

-- Define the set of natural numbers less than n
def F (n : ℕ) : Set ℕ := {x | x < n}

-- Prove the existence of an element z in F(n) such that min(a, z) = z for all a in F(n)
theorem exists_min_element (n : ℕ) (hn : n > 1) : ∃ z ∈ F n, ∀ a ∈ F n, min z a = z :=
begin
  -- Let z be the smallest element in F(n), which is 0
  let z := 0,
  -- Show that z is in F(n)
  have hz : z ∈ F n := by { simp [F], exact Nat.zero_lt_of_lt hn },
  -- Show that for all a in F(n), min(z, a) = z
  have hmin : ∀ a ∈ F n, min z a = z,
  { intros a ha,
    simp [F] at ha,
    -- Since z = 0 and a is non-negative, min(z, a) = 0
    exact Nat.min_eq_left (Nat.zero_le a) },
  -- Combine these results to conclude the theorem
  use [z, hz, hmin],
end
