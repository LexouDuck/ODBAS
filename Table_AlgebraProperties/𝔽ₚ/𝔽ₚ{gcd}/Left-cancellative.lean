import data.nat

namespace my_f_p

variables p : ℕ
variables (a b c : ℕ)

def F_p_gcd {m} : Type := ℤ/pℤ*

local notation `∘` := (*) [mod p]

lemma implies_b_eq_c_of_ab_ca (abc : ℕ) :
  a ≠ 0 → a ∘ b = a ∘ c → b = c :=
begin
  intros ha hbhc,
  have h: abc ≡ 0 [mod p],
  { rw [← Nat.mod_eq_of_lt (le_of_eq _), ← abc], simp },
  by_cases hb: b=0, hc: c=0;
    { use [hb, by simp [F_p_gcd, *]], use [hc, by simp [F_p_gcd, *]] },
  contrapose!,
  assume h_not_beq_c,
  have hbc: b+c ≡ 0 [mod p],
  { rw [← Nat.mod_eq_of_lt (le_of_eq _), ← (b+c)], simp },
  have hac: a*(b+c) ≡ 0 [mod p],
  { rw [mul_add, mul_zero, add_mul], simp },
  have h0: b+c+a*0 ≡ 0 [mod p],
  { apply Nat.mod_eq_of_lt, exact hbc },
  have h1: a*(b+c) = a*b + a*c,
  { simp only [add_comm, mul_add] },
  have h2: a*b + a*c ≡ 0 [mod p],
  { apply Nat.mod_eq_of_lt, exact hac },
  have h3: b+c+a*0 ≡ 0 [mod p],
  { rw [h1], simp only [add_comm, mul_zero] },
  have h4: b+c+a*0 = a*b + a*c,
  { apply Nat.mod_eq_of_lt, exact h2 },
  contradiction,
end

end my_f_p
