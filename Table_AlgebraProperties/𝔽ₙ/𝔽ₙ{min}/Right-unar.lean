import Mathlib.Data.Real.Basic

-- Let's assume we are working with real numbers as our set α
variable {α : Type*} [LinearOrder α]

-- Defining min as our operation
def min_op (x y : α) : α := min x y

-- Statement: For any `a, b, c : α`, does `min(b, a) = min(c, a)` hold in general?
example (a b c : α) : min_op b a = min_op c a ↔ (a ≤ b ∧ a ≤ c) ∨ (b = c) :=
begin
  -- Unfold the definition of min_op
  unfold min_op,

  -- Rewrite min(a, b) and min(c, a)
  split,
  { -- Forward implication
    intro h,
    by_cases hab : a ≤ b,
    { by_cases hac : a ≤ c,
      { left, split; assumption },
      { right,
        apply le_antisymm,
        { rw min_eq_right hab at h,
          rw min_eq_left (le_of_not_le hac) at h,
          exact le_of_eq h },
        { rw min_eq_left (le_of_not_le hac) at h,
          rw min_eq_right hab at h,
          exact le_of_eq h.symm } } },
    { rw min_eq_left (le_of_not_le hab) at h,
      right,
      apply le_antisymm,
      { rw min_eq_left (le_of_not_le hab) at h,
        exact le_of_eq h.symm },
      { rw min_eq_left (le_of_not_le hab) at h,
        exact le_of_eq h } } },
  { -- Backward implication
    intro h,
    cases h,
    { cases h with hab hac,
      rw min_eq_right hab,
      rw min_eq_right hac },
    { rw h } }
end
