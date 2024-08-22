import data.zmod.basic
import field_theory.finite


-- This assumes p is a prime number and the field of order p is represented by Zmod p.
variables (p : ℕ) [hp : fact (nat.prime p)]

-- Import zmod which provides the finite field structure.
open_locale classical
open zmod

-- Define the field of order p
def Fp : Type := zmod p

-- Now we prove that every element has an additive inverse.
lemma additive_inverse_exists (a : Fp p) : ∃ b : Fp p, a + b = 0 :=
begin
  -- The additive inverse in Zmod p is -a, and we need to show that this works
  use -a,
  -- By definition of additive inverse in Zmod, -a is indeed the element we need
  exact zmod.add_neg_eq_zero a,
end
