import data.nat

namespace my_f_p

variables p : ℕ
variables (a b : ℕ)

def F_p {m} : Type := ℤ/((p+1)*m)%ℤ

local notation `∘` := (+) [mod (p+1)]

lemma exists_b_of_a (a : ℕ) :
  ∃(b = 0), (b ∘ a) ∘ a = b ∘ (a ∘ a) [mod ((p+1)*m)] :=
begin
  intros,
  use [0, by simp [F_p]],
  simp [F_p, *],
end

end my_f_p
