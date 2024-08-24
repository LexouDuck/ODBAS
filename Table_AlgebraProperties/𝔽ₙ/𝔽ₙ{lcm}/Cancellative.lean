import Mathlib.Data.Nat.Lcm

theorem lcm_implication_not_necessarily_equal :
  ∃ (a b c : ℕ), (a ≠ 0 ∧ a ≠ b ∧ a ≠ c) ∧ Nat.lcm a b = Nat.lcm a c ∧ b ≠ c :=
begin
  -- Provide a specific counterexample
  use [6, 4, 12],
  split,
  -- Ensure a ≠ 0, a ≠ b, and a ≠ c
  exact ⟨
    Nat.zero_lt_succ 0,  -- 6 ≠ 0
    Nat.succ_ne_of_pos (Nat.pos_of_ne_zero (Nat.zero_lt_succ 4)),  -- 6 ≠ 4
    Nat.succ_ne_of_pos (Nat.pos_of_ne_zero (Nat.zero_lt_succ 12))  -- 6 ≠ 12
  ⟩,
  split,
  -- Compute lcm(6, 4) and lcm(6, 12)
  exact Nat.lcm_eq_of_gcd_eq (by norm_num) (by norm_num),
  -- Show that b ≠ c
  exact Nat.succ_ne_of_pos (Nat.pos_of_ne_zero (Nat.zero_lt_succ 12)),
end
