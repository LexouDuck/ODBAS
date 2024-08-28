import Mathlib.Data.Nat.Basic

-- Define the statement
def min_eq (a e : ℕ) : Prop :=
  ∃ n : ℕ, min a n = e

-- Prove the statement
theorem exists_n_for_min_eq (a e : ℕ) (h : e ≤ a) : min_eq a e :=
begin
  -- We need to show that there exists an n such that min a n = e
  -- Specifically, we will use n = e
  use e,
  -- We need to show that min a e = e
  have min_eq_e : min a e = e,
  { -- Since e ≤ a, min a e is e
    exact Nat.min_eq_left h,
  },
  -- Now, by choosing n = e, we have min a n = e
  exact min_eq_e,
end
