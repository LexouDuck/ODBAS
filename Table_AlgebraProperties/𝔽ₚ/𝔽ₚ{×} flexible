import data.nat.basic

--`ℤ/pℤ` where `p` is a prime number
variables {p : ℕ} [fact p.prime]

-- Define the finite field `𝔽_p` as `zmod p`
def Fp := zmod p

-- Define the binary operation `○` as multiplication
def op (a b : Fp) : Fp := a * b

-- Prove that (a ○ b) ○ a = a ○ (b ○ a)
theorem mul_assoc_comm (a b : Fp) : op (op a b) a = op a (op b a) :=
begin
  -- Unfold the definition of `op`
  unfold op,
  -- Use the commutative property of multiplication
  rw mul_comm b a,
  -- Use the associativity of multiplication
  exact mul_assoc a b a,
end
