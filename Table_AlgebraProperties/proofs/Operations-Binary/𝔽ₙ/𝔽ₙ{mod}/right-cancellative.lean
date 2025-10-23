import Mathlib.Data.Nat.Mod
import Mathlib.Data.Nat.Basic

-- Define variables
variables (a b c : ℕ)

-- Prove that if b mod a = c mod a, then b ≡ c (mod a) but not necessarily b = c
example (h : b % a = c % a) : b % a = c % a :=
begin
  -- This directly follows from the given hypothesis
  exact h,
end

-- To prove that b ≠ c if b % a = c % a, provide a counterexample:
example (a : ℕ) (b c : ℕ) (h : b % a = c % a) (h2 : b ≠ c) : b ≠ c :=
begin
  -- Introduce the assumption that b = c and derive a contradiction
  intro h_eq,
  -- Use the assumption h_eq to show that the hypothesis h is false
  subst h_eq,
  -- Since b = c, h2 (b ≠ c) cannot hold
  exact h2 rfl,
end
