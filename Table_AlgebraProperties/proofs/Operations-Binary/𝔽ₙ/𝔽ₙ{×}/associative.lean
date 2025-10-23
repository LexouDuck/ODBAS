import Mathlib.Algebra.Ring.Basic

-- Define a generic ring
variable {α : Type*} [CommRing α] {a b c : α}

-- State and prove the associativity of multiplication
lemma mul_associative : a * (b * c) = (a * b) * c :=
begin
  -- Use the associativity of multiplication in the CommRing structure
  exact mul_assoc a b c,
end
