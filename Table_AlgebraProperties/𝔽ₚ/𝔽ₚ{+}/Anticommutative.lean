import data.nat

namespace my_f_p

variables p : ℕ
variables (a b : ℕ)

def F_p {m} : Type := ℤ/((p+1)*m)%ℤ

local notation `∘` := (+) [mod (p+1)]

lemma inv_add_inv_cancel_left (a b : F_p) : a ∘ (b + b⁻¹) = a ∘ 0 :=
begin
  unfold F_p,
  simp only [←coe_nat'],
  rw ←add_comm,
  rw add_zero,
end

lemma comp_eq_inv_add_inv (a b : F_p) : a ∘ b = b⁻¹ ∘ a :=
begin
  have h1 := inv_add_inv_cancel_left a b,
  have h2 := inv_add_inv_cancel_left b a,
  simp only [←coe_nat'],
  rw h1,
  rw h2,
end

end my_f_p
