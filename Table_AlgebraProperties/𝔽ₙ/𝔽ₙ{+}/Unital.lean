import algebra.field
import data.finset
import data.nat.parity

-- Define a finite field of odd characteristic
variables {F : Type*} [field F] [fintype F] [char_p F p] [fact (p ≠ 2)]

-- Define the proposition
theorem add_self_eq_iff_eq {a b : F} : a + a = b + b ↔ a = b :=
begin
  -- Assume the given equality
  split,
  { intro h,
    -- Add -b to both sides
    have h_sub : a + a - b - b = 0,
    { rw [← sub_sub, h] },
    -- Simplify to show a - b = 0
    rw [sub_eq_zero] at h_sub,
    exact h_sub },
  { intro h,
    -- If a = b, then a + a = b + b by substitution
    rw h }
end
