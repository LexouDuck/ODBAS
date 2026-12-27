import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

theorem subtraction_modulo_equivalence (n : ℕ) (a b c : ℕ) (hn : n > 0) :
    (a - b) % n = (a - c) % n → b % n = c % n := by
  intro h
  -- Show that (c - b) ≡ 0 [MOD n]
  have h_diff : (c - b) % n = 0 := by
    rw [← Nat.sub_sub_self (Nat.sub_le a b), ← Nat.sub_sub_self (Nat.sub_le a c)]
    simp only [Nat.mod_sub_mod, h]
  -- Convert this to divisibility
  have h_dvd : n ∣ (c - b) := Nat.dvd_of_mod_eq_zero h_diff
  -- Now show b ≡ c [MOD n]
  rw [Nat.mod_eq_mod_iff_mod_sub_eq_zero, h_diff]
