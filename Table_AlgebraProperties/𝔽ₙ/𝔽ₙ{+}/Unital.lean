import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Parity

variables {F : Type*} [Field F] [Fintype F] [CharP F p] [Fact (p ≠ 2)]

-- Define the proposition
theorem add_self_eq_iff_eq {a b : F} : a + a = b + b ↔ a = b :=
begin
  split,
  { intro h,
    -- Add -b to both sides
    have h_sub : a + a - (b + b) = 0,
    { rw [← sub_sub, h] },
    -- Simplify to show a - b = 0
    exact sub_eq_zero.mp h_sub },
  { intro h,
    -- If a = b, then a + a = b + b by substitution
    rw h }
end
