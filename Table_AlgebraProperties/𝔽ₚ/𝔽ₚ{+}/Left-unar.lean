import data.nat

namespace my_f_p

variables p : ℕ
variables (a b c : ℕ)

def F_p {m} : Type := ℤ/((p+1)*m)%ℤ

local notation `∘` := (+) [mod (p+1)]

lemma exists_c_of_b (b : ℕ) :
  ∃(c ≤ b + (p+1)*nat.div 2 m - 1), a + c ≡ a + b [mod ((p+1)*m)] :=
begin
  intros,
  have h_le : c ≤ b + (p+1)*nat.div 2 m - 1, from Nat.le_refl _ _,
  use [c, by simp [F_p]],
  simp [F_p, *],
end

end my_f_p
