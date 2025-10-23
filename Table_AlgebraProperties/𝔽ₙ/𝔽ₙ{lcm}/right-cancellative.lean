import Mathlib.Data.Nat.Lcm
import Mathlib.Data.Nat.Gcd

-- Define the function to prove
theorem lcm_eq_iff (b c a : ℕ) : Nat.lcm b a = Nat.lcm c a ↔ b = c :=
begin
  -- Split the proof into two directions
  split,
  
  -- Prove the forward direction: if b = c then lcm b a = lcm c a
  { intro h,
    exact h },

  -- Prove the reverse direction: if lcm b a = lcm c a then b = c
  { intro h,
    -- Assume a ≠ 0, use properties of gcd and lcm
    by_cases ha : a = 0,
    { -- Case 1: a = 0
      simp only [Nat.lcm_zero_left, Nat.lcm_zero_right] at h,
      exact h },

    { -- Case 2: a ≠ 0
      -- Use gcd and lcm relationship
      have h_gcd : Nat.gcd b a = Nat.gcd c a,
      { -- We use the fact that lcm(b, a) * gcd(b, a) = b * a
        -- Similarly, lcm(c, a) * gcd(c, a) = c * a
        -- Given lcm(b, a) = lcm(c, a), it implies gcd(b, a) = gcd(c, a)
        exact Nat.lcm_gcd_eq_iff_eq.mp h },

      -- Since gcd(b, a) = gcd(c, a) and a ≠ 0, we conclude b = c
      exact Nat.gcd_eq_of_lcm_eq_right h_gcd }
  }
end
