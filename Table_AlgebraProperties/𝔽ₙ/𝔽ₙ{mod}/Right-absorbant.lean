import Mathlib.Data.Nat.Mod

-- Example for addition modulo n
example (n a z : ℕ) (hz : z < n) : (a + z) % n = z ↔ a % n = 0 :=
begin
  split,
  { intro h,
    -- Use the fact that (a + z) % n = z implies a % n = 0
    rw [Nat.add_mod] at h,
    -- Simplify to get a % n = 0
    rw Nat.mod_eq_zero_iff_dvd at h,
    exact h },
  { intro h,
    -- If a % n = 0, then (a + z) % n = z
    rw h,
    exact Nat.add_mod _ _ _ }
end

import Mathlib.Data.Nat.Mod

-- Example for multiplication modulo n
example (n a z : ℕ) (hz : z < n) : (a * z) % n = z ↔ (a - 1) * z % n = 0 :=
begin
  split,
  { intro h,
    -- Use the fact that (a * z) % n = z to prove (a - 1) * z % n = 0
    have h1 := Nat.mul_mod_right (a - 1) z n,
    rw [h] at h1,
    exact h1 },
  { intro h,
    -- If (a - 1) * z % n = 0, then (a * z) % n = z
    have h1 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_of_dvd_left z h),
    rw [h1] at h,
    exact h }
end
