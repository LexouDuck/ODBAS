import Mathlib.Data.Nat.Gcd

-- Define gcd operation for natural numbers
def gcd_op (a b : ℕ) : ℕ := Nat.gcd a b

-- Check if gcd(a, b) = c holds
example (a b c : ℕ) : gcd_op a b = c ↔ c ∣ a ∧ c ∣ b ∧ ∀ d, d ∣ a → d ∣ b → d ≤ c :=
begin
  split,
  { intro h,
    rw [← h],
    exact ⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b, Nat.gcd_le_left a b⟩ },
  { rintro ⟨h1, h2, h3⟩,
    exact Nat.gcd_eq_right h1 h2 }
end
