import data.zmod.basic

-- Define the finite field F_n as the integers modulo n
-- Here, `zmod n` represents ℤ/nℤ, the integers modulo n
variables (n : ℕ) [fact (0 < n)]

-- The additive identity in ℤ/nℤ is 0
example (a : zmod n) : ∃ (a_inv : zmod n), a + a_inv = 0 :=
begin
  -- The additive inverse of a is -a in zmod n
  use -a,
  -- Prove that a + (-a) = 0
  exact add_neg_self a,
end
