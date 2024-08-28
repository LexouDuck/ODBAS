import Mathlib.Data.Nat.Basic
import Mathlib.Data.Set.Basic

-- Open the required namespaces
open Nat Set

-- Define the set S and the element a
variables {n : ℕ} {a : ℕ} {S : Set ℕ}

-- Assume S is a subset of ℕ
-- and we want to show that there exists z in S such that z ≤ a
theorem exists_z_in_S (hS : ∃ z ∈ S, z ≤ a) : ∃ z ∈ S, min z a = z :=
begin
  -- We know there exists some z in S with z ≤ a
  cases hS with z hz,
  -- Extract the fact that z is in S and z ≤ a
  exact ⟨z, hz.1, Nat.min_eq_left hz.2⟩,
end
