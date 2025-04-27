import Mathlib.Data.Complex.Basic

variable (a b c : ℂ)

def IsIdempotent (x : ℂ) : Prop :=
  x + x = x

theorem zero_is_idempotent : IsIdempotent (0 : ℂ) := by
  unfold IsIdempotent
  simp

theorem only_zero_is_idempotent (x : ℂ) (h : IsIdempotent x) : x = 0 := by
  unfold IsIdempotent at h
  have h' : x + x = x ↔ x = 0 := by
    rw [← sub_eq_zero]
    rw [add_sub_cancel]
    rw [sub_eq_zero]
  exact h' h

def IsZeropotent (x : ℂ) : Prop :=
  ∃ n : ℕ, n > 0 ∧ x^n = 0

theorem zero_is_zeropotent : IsZeropotent (0 : ℂ) := by
  use 1
  constructor
  · norm_num
  · simp

theorem only_zero_is_zeropotent (x : ℂ) (h : IsZeropotent x) : x = 0 := by
  unfold IsZeropotent at h
  rcases h with ⟨n, hnpos, hxneq0⟩
  cases n
  case zero =>
    exfalso
    exact Nat.not_lt_zero 0 hnpos
  case succ n' =>
    induction n' with
    | zero =>
        exact eq_zero_of_pow_eq_zero 1 hxneq0
    | succ n'' ih =>
        exact eq_zero_of_pow_eq_zero (Nat.succ (Nat.succ n'')) hxneq0
