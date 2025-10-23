import Mathlib.Data.Nat.Gcd -- Import gcd module

-- Example to disprove gcd a b = gcd a c → b = c
example : ¬ ∀ (a b c : ℕ), Nat.gcd a b = Nat.gcd a c → b = c :=
begin
  -- Provide a counterexample
  let a := 6,
  let b := 4,
  let c := 2,
  have h : Nat.gcd a b = Nat.gcd a c := by norm_num,
  have h_eq : b ≠ c := by norm_num,
  exact h_eq (h.symm),
end

-- Example to disprove gcd b a = gcd c a → b = c
example : ¬ ∀ (a b c : ℕ), Nat.gcd b a = Nat.gcd c a → b = c :=
begin
  -- Provide a counterexample
  let a := 6,
  let b := 8,
  let c := 4,
  have h : Nat.gcd b a = Nat.gcd c a := by norm_num,
  have h_eq : b ≠ c := by norm_num,
  exact h_eq (h.symm),
end
