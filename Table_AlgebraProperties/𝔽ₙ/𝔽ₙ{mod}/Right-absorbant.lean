import data.nat.basic

-- Define the modulo operation
def F_n := ℕ -- The set of natural numbers modulo n

-- Example for addition modulo n
example (n a z : ℕ) (hz : z < n) : (a + z) % n = z ↔ a % n = 0 :=
begin
  split,
  { intro h,
    rw ← nat.add_mod at h,
    rw mod_eq_zero_iff_dvd at h,
    exact h, },
  { intro h,
    rw h,
    exact nat.add_mod _ _ _, }
end
###mult
import data.nat.basic

-- Define the modulo operation
def F_n := ℕ -- The set of natural numbers modulo n

-- Example for multiplication modulo n
example (n a z : ℕ) (hz : z < n) : (a * z) % n = z ↔ (a - 1) * z % n = 0 :=
begin
  split,
  { intro h,
    have h1 := nat.mul_mod_right (a - 1) z n,
    rw h at h1,
    exact h1, },
  { intro h,
    have h1 := nat.mod_eq_zero_of_dvd (nat.dvd_mul_of_dvd_left _ h),
    rw ← h1 at h,
    exact h, }
end
