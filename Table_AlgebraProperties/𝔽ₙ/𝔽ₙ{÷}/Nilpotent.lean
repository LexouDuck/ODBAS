-- Lemma: For any non-zero `a`, repeated division with `n = 2` results in 1
lemma repeated_division_n_2 (a : ℝ) (h : a ≠ 0) : repeated_division a 2 = 1 :=
begin
  unfold repeated_division,
  rw if_neg (nat.pos_of_ne_zero (nat.succ_pos 1)),
  simp,
  exact div_self h,
end

-- Lemma: For `n > 2`, if `a ≠ 1`, then the repeated division does not equal 1
lemma repeated_division_n_gt_2 (a : ℝ) (n : ℕ) (hn : n > 2) (h : a ≠ 1) : repeated_division a n ≠ 1 :=
begin
  induction n with d hd,
  { simp at hn, exact false.elim (nat.not_lt_zero _ hn) },
  { cases d,
    { simp at hn, exact false.elim (nat.not_lt_zero _ hn) },
    { unfold repeated_division,
      rw if_neg (nat.pos_of_ne_zero (nat.succ_pos d)),
      exact hd (nat.lt_succ_iff.mp hn) h } },
end
