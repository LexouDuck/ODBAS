import data.zmod.basic

-- Define the finite field F_p where p is a prime number
def F_p (p : ℕ) [fact (nat.prime p)] := zmod p

-- Open the zmod namespace to use its properties
open zmod

-- Let p be a prime number
variables {p : ℕ} [fact (nat.prime p)]

-- Define three elements a, b, c in F_p
variables (a b c : F_p p)

-- Prove that addition in F_p is associative
example : (a + b) + c = a + (b + c) :=
begin
  exact add_assoc a b c,
end
