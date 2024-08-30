import Mathlib.Data.Nat.Basic 
import Mathlib.Data.Set.Basic 
import Mathlib.Order.Lattice

-- Define a finite set of natural numbers (for simplicity, we'll assume it's a set of natural numbers)
def S : Set ℕ := {0, 1, 2, 3, 4} -- Example set of natural numbers

-- Define a function to get the maximum element of the set
def maxElement (S : Set ℕ) : ℕ :=
  if h : S.Nonempty then Classical.some (Set.exists_max h) else 0

-- Prove that maxElement is absorbent
theorem maxElementAbsorbent (a : ℕ) (S : Set ℕ) (h : S.Nonempty) :
  ∃ (z ∈ S), max a z = z :=
begin
  -- Get the maximum element of the set
  let z := maxElement S,
  
  -- Prove that the maximum element belongs to the set
  have z_in_S : z ∈ S := Classical.some_spec (Set.exists_max h),
  
  -- Show that max a z = z
  have max_a_z : max a z = z,
  {
    -- Use the fact that z is the maximum of the set
    exact le_max_left a z,
  },

  -- Construct the existential proof
  use [z, z_in_S],
  exact max_a_z,
end
