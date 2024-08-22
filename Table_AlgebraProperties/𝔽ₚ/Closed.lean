-- Import the required libraries
import data.zmod.basic
import algebra.field

-- Open the required namespaces
open zmod

-- Define the finite field 𝔽_p where p is a prime number
variables (p : ℕ) [fact (nat.prime p)]

-- Define two elements a and b in 𝔽_p
variables (a b : zmod p)

-- Prove the closure of addition in 𝔽_p
example : (a + b) ∈ (zmod p) :=
begin
  -- By definition of addition in zmod p, the result is in zmod p
  exact zmod.add_def a b,
end
