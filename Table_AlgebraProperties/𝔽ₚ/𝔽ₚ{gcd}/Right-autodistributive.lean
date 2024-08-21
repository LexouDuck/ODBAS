import data.nat

namespace my_f_p

variables p : ℕ
variables (a b c : ℕ)

def F_p_gcd {m} : Type := ℤ/pℤ*

local notation `∘` := (*) [mod p]

lemma exists_a_or_bcba_c_of_bca_a (abc : ℕ) :
  ∃(a=0 ∨ (b*c-b*a*c)*a ≡ 0 [mod p]), (b ∘ c) ∘ a = (b ∘ a) ∘ (c ∘ a) [mod p] :=
begin
  intros,
  have h: abc ≡ 0 [mod p],
  { rw [← Nat.mod_eq_of_lt (le_of_eq _), ← abc], simp },
  by_cases ha: a=0, hb: b*c-b*a*c*a=0;
    { use [hb, by simp [F_p_gcd, *]], use [ha, by simp [F_p_gcd, *]] }
end

end my_f_p
