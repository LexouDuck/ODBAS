import data.nat

namespace my_f_p

variables p : ℕ
variables (a b : ℕ)

def F_p {m} : Type := ℤ/((p+1)*m)%ℤ

local notation `∘` := (+) [mod (p+1)]

lemma exists_b_of_p (p : ℕ) :
  ∃(b ≤ (p+1)*nat.div 2 m - 1), a + 2*b ≡ 0 [mod ((p+1)*m)] :=
begin
  intros,
  have h_le : b ≤ (p+1)*nat.div 2 m - 1, from Nat.le_refl _ _,
  use [b, by simp [F_p]],
  simp [F_p, *],
end
