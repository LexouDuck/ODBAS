import Mathlib.Data.Rat.Basic

theorem cancellative_rat (a b c : ℚ) :
    (a - c = b - c ∧ c - a = c - b) → a = b := by

  intro h
  cases h with
  | intro h_right h_left =>

  have a_eq_b_right : a = b := by
    apply sub_eq_iff_eq_add at h_right
    apply sub_eq_iff_eq_add at h_right

    exact Eq.symm (add_right_cancel h_right )


  /-let hsub (sub_eq_of_eq sub ) a c d -/
  --apply add_left_inj c -c = c + -a == b - c + C
  --`c_eq a = b → a = b

  exact a_eq_b_right

end Cancellative
