import Mathlib.Data.Complex.Basic

def is_positive (z : ℂ) : Prop :=
  ∃ (r : ℝ), r > 0 ∧ z = r

-- Define addition for positive complex numbers
def add_positive (a b : ℂ) : Prop :=
  ∃ (c : ℂ), is_positive a ∧ is_positive b ∧ c = a + b

-- Define multiplication for positive complex numbers
def mul_positive (a b : ℂ) : Prop :=
  ∃ (c : ℂ), is_positive a ∧ is_positive b ∧ c = a * b

end
