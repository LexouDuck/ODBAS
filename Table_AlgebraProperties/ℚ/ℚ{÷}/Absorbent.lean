import Mathlib.Data.Rat.Basic

def a : ℚ := 1
def b : ℚ := 2
def c : ℚ := 3

example : (a / b) / c ≠ a / (b / c) := by
  have lhs : (a / b) / c = 1 / 6 := by
    simp [a, b, c, Rat.div_def]
    norm_num

  have rhs : a / (b / c) = 3 / 2 := by
    simp [a, b, c, Rat.div_def]
    norm_num

  intro h -- Assume for contradiction that (a/b)/c = a/(b/c)
  apply Rat.ne_of_num_ne_num
  simp [lhs, rhs]
  norm_num -- Shows that 1 ≠ 9, completing the proof

-- Define counterexample values for the second interpretation
def a2 : ℚ := 1
def b2 : ℚ := 2

--Show that (a2 / b2) / b2 ≠ a2 / (b2 / b2)
example : (a2 / b2) / b2 ≠ a2 / (b2 / b2) := by
  have lhs : (a2 / b2) / b2 = 1 / 4 := by
    simp [a2, b2, Rat.div_def]
    norm_num

  have rhs : a2 / (b2 / b2) = 1 := by
    simp [a2, b2, Rat.div_def]
    norm_num

  intro h
  apply Rat.ne_of_num_ne_num
  simp [lhs, rhs]
  norm_num
