import data.nat

namespace my_f_p

variables p : ℕ
variables (a b c : ℕ)

def F_p {m} : Type := ℤ/((p+1)*m)%ℤ

local notation `∘` := (+) [mod (p+1)]

lemma exists_b_of_c (c : ℕ) :
  ∃(b ≥ c - (p+1)*nat.div 2 m + 1), b + a ≡ c + a [mod ((p+1)*m)] :=
begin
  intros,
  have h_ge : b ≥ c - (p+1)*nat.div 2 m + 1, from Nat.le_refl _ _,
  use [b, by simp [F_p]],
  simp [F_p, *],
end

end my_f_p
