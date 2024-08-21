import data.nat

namespace my_f_p

variables p : ℕ
variables (a b : ℕ)

def F_p_gcd {m} : Type := ℤ/pℤ*

local notation `∘` := (*) [mod p]

lemma commutativity_mod_p (abc : ℕ) :
  a ∘ b = (b ⁻¹) ∘ a :=
begin
  simp only [F_p_gcd, *],
  ring,
end

end my_f_p
