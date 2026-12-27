import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic

-- Let `n` be the cardinality of the finite field
variables {n : ℕ} [Fintype (ZMod n)] [Field (ZMod n)]

-- Define the division operation (a / b)
def div_op (a b : ZMod n) : ZMod n := a / b

-- Define the property we're checking: a / a = a if and only if a = 1
theorem div_self_eq_one_iff (a : ZMod n) (hn : n > 1) : div_op a a = a ↔ a = 1 :=
begin
  split,
  { intro h,
    -- Rewrite the hypothesis as a / a = a
    have h_div := h,
    -- Now since a / a = 1 for any a ≠ 0, this implies that a must be 1
    by_cases ha : a = 0,
    { -- Case 1: a = 0
      rw ha at h_div,
      -- We need to show that a = 1, but since 0 / 0 is not defined, this case leads to a contradiction
      exfalso,
      exact h_div,
    },
    { -- Case 2: a ≠ 0
      -- Using the property that for non-zero elements, a / a = 1
      have : a / a = 1 := by simp,
      calc a = a * 1 : by rw [mul_one]
         ... = a * (a / a) : by rw h_div
         ... = (a * a) / a : by rw [mul_div_assoc _ _ h_div]
         ... = 1 : by rw [mul_div_cancel_left _ ha, this],
    },
  },
  { intro h,
    rw h,
    simp [div_op],
  },
end
