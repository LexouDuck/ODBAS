import data.nat

namespace my_f_p

variables p : ℕ
variables (a : ℕ)

def F_p_gcd {m} : Type := ℤ/pℤ*

local notation `∘` := (*) [mod p]

lemma exists_inv_mod_p (a : ℕ) :
  ∃(z ∈ ℤ/pℤ), a ∘ z ≡ z [MOD p] :=
begin
  -- find the multiplicative inverse of a modulo p
  -- this is possible because the group is cyclic, i.e., every element has an inverse
  use a⁻¹,
  simp only [F_p_gcd, *],
end

end my_f_p
