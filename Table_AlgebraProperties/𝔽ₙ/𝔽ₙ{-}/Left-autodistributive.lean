import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Mod.Basic

theorem subtraction_modulo_equivalence (n : ℕ) (a b c : ℕ) (h : n > 0) :
    (a - b) % n = (a - c) % n → b % n = c % n := by
  intro h_eq
  -- Work modulo n: in ℕ, subtraction can underflow, so we need to switch to ℤ
  have := congr_arg (fun x => (x : ℤ)) h_eq
  simp only [Int.ofNat_mod, Int.ofNat_sub] at this

  -- Now work in ℤ, where subtraction is always defined
  -- (↑a - ↑b) ≡ (↑a - ↑c) mod n → ↑b ≡ ↑c mod n
  -- So: ↑b ≡ ↑c mod n → b ≡ c mod n in ℕ
  have h_mod : ((b : ℤ) - c) % n = 0 := by
    rw [← sub_sub, sub_eq_sub_iff_eq_sub] at this
    rw [Int.sub_sub, Int.sub_sub_cancel_left] at this
    exact (Int.mod_eq_zero_of_dvd _).mpr (by rw [← Int.ofNat_sub]; exact Int.coe_nat_dvd.2 ⟨(b - c) / n, by simp⟩)

  -- Apply ℤ mod equivalence
  exact (Nat.mod_eq_mod_iff_mod_sub_eq_zero h).mpr (Int.coe_nat_inj.mp (Int.mod_eq_zero_iff_dvd.mp h_mod))
