import Mathlib.Data.Zmod.Basic

-- Define a prime and a finite field
def p : ℕ := 5
def F_p := ZMod p

-- Example of a unique solution for addition in F_p
example (a b : F_p) : ∃! x : F_p, x + a = b :=
begin
  use b - a,
  split,
  { exact sub_add_cancel b a, },
  { intros x h,
    rw [h, sub_eq_iff_eq_add] at h,
    exact h, },
end

-- Example of a unique solution for multiplication in F_p
example (a b : F_p) (a_ne_zero : a ≠ 0) : ∃! x : F_p, x * a = b :=
begin
  use b * a⁻¹,
  split,
  { exact mul_right_inv a_ne_zero b, },
  { intros x h,
    rw [h, mul_right_inv a_ne_zero] at h,
    exact h, },
end
