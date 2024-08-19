-- Import necessary modules
import data.fintype.basic
import algebra.field
import tactic

-- Let `n` be the cardinality of the finite field
variables {n : ℕ} [fintype (zmod n)]

-- Define the division operation (a / a)
def div_op (a : zmod n) (b : zmod n) : zmod n := a / b

-- Define the property we're checking: a / a = a if and only if a = 1
theorem div_self_eq_one_iff (a : zmod n) (hn : n > 1) : div_op a a = a ↔ a = 1 :=
begin
  -- Assume that `a / a = a`
  split,
  { intro h,
    -- Rewrite the hypothesis as a / a = a
    have h_div := eq.symm h,
    -- Now since a / a = 1 for any a ≠ 0, this implies that a must be 1
    have : a = 1,
    { calc a = a * 1 : by rw mul_one a
         ... = a * (a / a) : by rw h_div
         ... = (a * a) / a : by rw mul_div_assoc' _ _ h
         ... = 1 : by rw mul_div_cancel' _ h,
    },
    exact this,
  },
  -- The reverse implication is straightforward: if a = 1, then a / a = 1 = a
  { intro h,
    rw h,
    simp [div_op],
  },
end
