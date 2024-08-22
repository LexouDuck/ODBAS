import data.nat.gcd -- Import gcd module

-- Define gcd operation for natural numbers
def gcd_op (a b : ℕ) : ℕ := nat.gcd a b

-- Check if gcd(a, b) = c holds
example (a b c : ℕ) : gcd_op a b = c ↔ c ∣ a ∧ c ∣ b ∧ ∀ d, d ∣ a → d ∣ b → d ≤ c :=
begin
  split,
  { intro h,
    rw ←h,
    exact ⟨nat.gcd_dvd_left a b, nat.gcd_dvd_right a b, nat.gcd_le_left⟩ },
  { rintro ⟨h1, h2, h3⟩,
    exact nat.gcd_eq_right h1 h2 }
end
