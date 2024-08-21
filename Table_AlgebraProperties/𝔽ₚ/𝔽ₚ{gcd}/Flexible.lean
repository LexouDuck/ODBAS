import data.nat

namespace my_f_p

variables p : ℕ
variables (a b : ℕ)

def F_p_gcd {m} : Type := ℤ/pℤ*

local notation `∘` := (*) [mod p]

lemma assoc_mul_mod_p (abc : ℕ) :
  ((a ∘ b) ∘ a) = (a ∘ (b ∘ a)) :=
begin
  simp only [F_p_gcd, *],
  ring,
end

end my_f_p
