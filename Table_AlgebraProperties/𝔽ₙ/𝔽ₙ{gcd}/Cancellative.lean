import data.nat.gcd -- Import gcd module

-- Example to disprove a ∘ b = a ∘ c ⇒ b = c
example : ¬ (∀ (a b c : ℕ), nat.gcd a b = nat.gcd a c → b = c) :=
begin
  -- Provide a counterexample
  let a := 6,
  let b := 4,
  let c := 2,
  have h : nat.gcd a b = nat.gcd a c := by norm_num,
  have h_eq : b ≠ c := by norm_num,
  exact h_eq ∘ h,
end

-- Example to disprove b ∘ a = c ∘ a ⇒ b = c
example : ¬ (∀ (a b c : ℕ), nat.gcd b a = nat.gcd c a → b = c) :=
begin
  -- Provide a counterexample
  let a := 6,
  let b := 8,
  let c := 4,
  have h : nat.gcd b a = nat.gcd c a := by norm_num,
  have h_eq : b ≠ c := by norm_num,
  exact h_eq ∘ h,
end
