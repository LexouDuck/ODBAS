import Mathlib.Data.ZMod.Basic -- Import finite field module
import Mathlib.Order.Lattice -- For supremum and max operations
import Mathlib.Data.Set.Basic -- For set operations

-- Define p as a prime number
def p : ℕ := 5

-- Define F_p as the finite field with p elements
def F_p := ZMod p

-- Max operation on F_p
def max_op (a b : F_p) : F_p := max a b

-- Existence of z such that a ○ z = z
example (a : F_p) (S : Set F_p) : ∃ z ∈ S, max_op a z = z :=
begin
  -- Choose the maximum element in S that is greater than or equal to a
  let S' := S ∩ { x | x ≥ a },
  have h_S'_nonempty : S'.Nonempty,
  { 
    -- The set S' is non-empty since it contains elements greater than or equal to a
    obtain ⟨z, hz⟩ := Set.nonempty_of_exists (S' : Set F_p),
    exact ⟨z, hz⟩,
  },
  let z := Sup S',
  use z,
  split,
  { 
    -- Proof that z is in S
    have h_z_in_S : z ∈ S,
    { 
      -- Supremum of a subset of S is in S, since S is an upper bound
      exact Set.mem_sSup S' (Set.inter_subset_right _ _),
    },
    exact h_z_in_S,
  },
  { 
    -- Proof that max_op a z = z
    exact le_sSup (Set.inter_subset_right _ _) (le_max_right a z),
  },
end
