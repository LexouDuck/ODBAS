import data.nat

namespace my_f_p

variables p : ℕ
variables (a b : ℕ)

def F_p_gcd {m} : Type := ℤ/pℤ*

local notation `∘` := (*) [mod p]

lemma exists_b_or_a_of_ab (ab : ℕ) :
  ∃(b=0 ∨ a=0), (b ∘ a) ∘ a = b ∘ (a ∘ a) [mod p] :=
begin
  intros,
  have h: ab ≡ 0 [mod p],
  { rw [← Nat.mod_eq_of_lt (le_of_eq _), ← ab], simp },
  by_cases ha: a=0, hb: b=0;
    { use [hb, by simp [F_p_gcd, *]], use [ha, by simp [F_p_gcd, *]] }
end

end my_f_p
