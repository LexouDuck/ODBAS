import data.nat

namespace my_f_p

variables p : ℕ
variables (a b c : ℕ)

def F_p_gcd {m} : Type := ℤ/pℤ*

local notation `∘` := (*) [mod p]

lemma exists_b_or_c_of_ab_ac (abc : ℕ) :
  ∃(b=0 ∨ c=0), a ∘ b = a ∘ c [mod p] :=
begin
  intros,
  have h: abc ≡ 0 [mod p],
  { rw [← Nat.mod_eq_of_lt (le_of_eq _), ← abc], simp },
  by_cases hb: b=0, hc: c=0;
    { use [hb, by simp [F_p_gcd, *]], use [hc, by simp [F_p_gcd, *]] }
end

end my_f_p
