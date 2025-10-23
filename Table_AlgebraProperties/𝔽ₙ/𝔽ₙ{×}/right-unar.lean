import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Gcd
import Mathlib.Data.Int.Modeq

-- Define the theorem
theorem mul_eq_mul_iff_eq {n a b c : ℕ} (h : n > 1) (ha : a.gcd n = 1) :
  (a * b) % n = (a * c) % n → b % n = c % n :=
begin
  intro h1,
  -- Convert the congruence to an equivalence in ℤ modulo n
  have h_mod : ((a * b : ℤ) - (a * c : ℤ)) % (n : ℤ) = 0,
  { rw [Int.coe_nat_mul, Int.coe_nat_mul, Int.coe_nat_sub (a * b) (a * c), ← Int.mod_eq_zero_of_dvd],
    apply Int.dvd_sub,
    rw [← Int.coe_nat_mod, ← Int.coe_nat_mod, h1], -- Convert to ℤ for modular reasoning
    exact dvd_rfl, },

  -- Rewrite the difference using distributivity
  rw [Int.mul_sub] at h_mod,
  
  -- Apply Bezout's lemma since gcd(a, n) = 1 implies a has an inverse modulo n
  have ha_inv := (Nat.isCoprime_iff_gcd_eq_one.mp ha).symm,
  
  -- Use multiplicative inverse in ℤ
  obtain ⟨u, v, huv⟩ := ha_inv,
  have : ((u * (a : ℤ)) * (b - c : ℤ)) % (n : ℤ) = (b - c : ℤ) % (n : ℤ),
  { rw [mul_assoc, huv, one_mul], },
  
  -- Rewrite using modular arithmetic properties
  have : ((u : ℤ) * ((a : ℤ) * (b - c : ℤ))) % (n : ℤ) = 0 := by {
    rw [mul_assoc, huv, one_mul, ← Int.mul_sub, h_mod, mul_zero], },

  -- Since the product is 0 modulo n, (b - c) must be divisible by n in ℤ
  rw [Int.mod_eq_zero_of_dvd, Int.dvd_sub, ← Int.coe_nat_mod, ← Int.coe_nat_mod],
  { exact Int.dvd_rfl, },
end
