import Mathlib.Data.Real.Basic
import Mathlib.Tactic

-- Define the repeated division function
def repeated_division (a : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then a
  else repeated_division (a / 2) (n - 1)

-- Lemma: For any non-zero `a`, repeated division with `n = 2` results in 1
lemma repeated_division_n_2 (a : ℝ) (h : a ≠ 0) : repeated_division a 2 = 1 :=
begin
  -- Unfold the definition of `repeated_division`
  unfold repeated_division,
  -- `n = 2` so `n - 1 = 1` and `a / 2 / 2` simplifies to `a / 4`
  rw if_neg (by norm_num : 2 ≠ 0),
  simp only [nat.sub_one, repeated_division],
  -- Simplify `a / 2 / 2` to `a / 4`
  rw [div_div, div_self h],
  norm_num,
end

-- Lemma: For `n > 2`, if `a ≠ 1`, then the repeated division does not equal 1
lemma repeated_division_n_gt_2 (a : ℝ) (n : ℕ) (hn : n > 2) (h : a ≠ 1) : repeated_division a n ≠ 1 :=
begin
  induction n using nat.strong_induction_on with d hd,
  -- Base case: `n = 0` is not possible since `n > 2`
  { simp at hn, exact false.elim (nat.not_lt_zero _ hn) },
  -- Inductive step: use `d` as the previous value of `n`
  cases d,
  -- Case `d = 0` is not valid in our context since `n > 2`
  { simp at hn, exact false.elim (nat.not_lt_zero _ hn) },
  -- Case `d > 0`
  { unfold repeated_division,
    -- Handle the condition for `n - 1 > 2`
    rw if_neg (by norm_num : (d + 1) - 1 ≠ 0),
    apply hd,
    -- Prove that `d > 1` by using `n > 2`
    linarith [hn],
    -- Show that `a ≠ 1` implies `repeated_division a (n - 1) ≠ 1`
    exact h }
end
