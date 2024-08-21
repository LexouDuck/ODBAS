import data.nat

namespace my_f_p

variables p : ℕ
variables (a z : ℕ)

def F_p {m} : Type := ℤ/((p+1)*m)%ℤ

local notation `∘` := (+) [mod (p+1)]

lemma exists_a_of_z (p : ℕ) (z : ℕ) (h_lt : z < (p+1)*2) :
  ∃(k ≤ 1), a = -z + k * (p+1)*2 :=
begin
  intros,
  let k := nat.floor ((p+1)*2 / (p+1)),
  use [k, by simp [F_p]],
  simp [F_p, *, h_lt],
end

end my_f_p
