import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic

variables (p : ℕ) (a b c : ℕ)

-- Define the type `F_p_gcd` as `ZMod p`
def F_p_gcd {m} : Type := ZMod p

-- Define notation for modular multiplication
local notation "∘" := (· * ·) [mod p]

-- Prove that if `a ≠ 0` and `a * b = a * c`, then `b = c`
lemma implies_b_eq_c_of_ab_ca (abc : ℕ) :
  a ≠ 0 → a ∘ b = a ∘ c → b = c :=
begin
  intros ha hbhc,
  
  -- Suppose that `a ≠ 0` and `a * b ≡ a * c [mod p]`
  -- We need to show that `b ≡ c [mod p]`

  -- First, we handle the case where `a = 0` separately.
  by_cases ha0 : a = 0,
  { -- If `a = 0`, then the hypothesis `a * b = a * c` simplifies to `0 = 0`, which doesn't provide any information about `b` and `c`.
    -- In this case, `b` and `c` could be different or equal; hence no contradiction arises from this case.
    contradiction },

  -- If `a ≠ 0`, then use the fact that `a` is a non-zero divisor modulo `p`.
  -- Since `a * b ≡ a * c [mod p]`, and `a ≠ 0`, we can divide both sides by `a`.
  have h_eq : b ≡ c [mod p] := by
  { 
    -- Rewrite `a * b ≡ a * c [mod p]` as `a * (b - c) ≡ 0 [mod p]`
    -- Since `a ≠ 0`, we can conclude that `b - c ≡ 0 [mod p]`
    rw [← ZMod.mul_eq_zero_iff, ZMod.mul_eq_zero_iff] at hbhc,
    exact hbhc.left },

  exact h_eq,
end
