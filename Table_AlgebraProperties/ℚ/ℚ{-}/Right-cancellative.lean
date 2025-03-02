import Mathlib.Data.Rat.Basic

theorem right_cancellative_rat (a b c : ℚ) : a - c = b - c → a = b := by
  -- Assume a - c = b - c
  intro h
  -- Add c to both sides
  have h' : a - c + c = b - c + c := Eq.symm (Eq.symm (add_right h c))
  -- Simplify
  have h'' : a - c + c = a := sub_add_cancel a c
  have h''' : b - c + c = b := sub_add_cancel b c
  -- Combine the equalities
  rw [h'', h'''] at h' -- Correct use of 'rw'
  -- Return the result
  exact h'

example : ∃ (a b c : ℚ), a - c = b - c → a = b := by
  use 1, 2, 3
  intro h
  exact right_cancellative_rat 1 2 3 h -- Correctly uses our function on our values
end RightCancellative
