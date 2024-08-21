import data.nat

namespace my_f_p

variables p : ℕ
variables (a b : ℕ)

def F_p {m} : Type := ℤ/((p+1)*m)%ℤ

local notation `∘` := (+) [mod (p+1)]

lemma commutativity (a b : F_p) : a ∘ b = b ∘ a :=
begin
  unfold F_p,
  simp only [←coe_nat'],
  rw ←add_comm,
end

end my_f_p
