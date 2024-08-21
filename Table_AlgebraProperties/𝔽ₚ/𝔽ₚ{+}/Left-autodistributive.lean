import data.nat

namespace my_f_p

variables p : ℕ
variables (a b c : ℕ)

def F_p {m} : Type := ℤ/((p+1)*m)%ℤ

local notation `∘` := (+) [mod (p+1)]

lemma exists_a_of_b_c (b c : ℕ) :
  ∃(a ≤ c + (p+1)*nat.div 2 m - 1), a ∘ (b ∘ c) = (a ∘ b) ∘ (a ∘ c) [mod ((p+1)*m)] :=
begin
  intros,
  have h_le : a ≤ c + (p+1)*nat.div 2 m - 1, from Nat.le_refl _ _,
  use [a, by simp [F_p]],
  simp [F_p, *],
end

end my_f_p
