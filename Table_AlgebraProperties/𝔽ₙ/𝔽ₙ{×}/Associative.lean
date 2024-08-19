import algebra.ring

-- Define a generic ring
variables {α : Type*} [comm_ring α] {a b c : α}

-- State and prove the associativity of multiplication
lemma mul_associative : a * (b * c) = (a * b) * c :=
begin
  -- Use the associativity of multiplication in the comm_ring structure
  exact mul_assoc a b c,
end
