import data.nat
import data.zmod.basic

namespace my_f_p

variables p : ℕ
variables (a b : ℤ)

def F_p_gcd {m} : Type := ℤ/mℤ

local notation `∘` := (*) [mod m]

lemma inverse_relationship_mod_p (abc : ℤ) :
  a ∘ b = (b ⁻¹) ∘ a :=
begin
  sorry,
end

end my_f_p
