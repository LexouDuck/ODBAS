import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Basic

variable {F : Type*} [Field F] [Fintype F]

/-- In any field, subtraction is injective in its second argument -/
theorem subtract_eq_iff_eq {a b c : F} : a - b = a - c ↔ b = c := by
  constructor
  · intro h
    -- More direct approach using field properties
    rw [← sub_right_inj (a := a), sub_sub, sub_sub] at h
    exact neg_injective h
  · intro h
    rw [h]

theorem eq_of_sub_eq_sub {a b c : F} (h : a - b = a - c) : b = c :=
  sub_right_inj.mp h
