import Mathlib.Data.Complex.Basic


-- A magma (S, *) is left semimedial if (x * y) * (z * w) = (x * z) * (y * w) for all x, y, z, w ∈ S.
-- A magma (S, *) is right semimedial if (x * y) * (z * w) = (x * w) * (y * z) for all x, y, z, w ∈ S.

-- Let's consider left semimediality in the context of addition. It would mean:
-- (a + b) + (c + d) = (a + c) + (b + d)

-- Prove that complex addition is left semimedial: (a + b) + (c + d) = (a + c) + (b + d)
theorem complex_addition_left_semimedial (a b c d : ℂ) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Complex.add_assoc, Complex.add_comm b, Complex.add_assoc]


--Show that complex addition is right semimedial: (a + b) + (c + d) = (a + d) + (b + c)
theorem complex_addition_right_semimedial (a b c d : ℂ) : (a + b) + (c + d) = (a + d) + (b + c) := by
  rw [Complex.add_assoc, Complex.add_comm b, Complex.add_assoc, Complex.add_comm c, Complex.add_comm d]

-- Prove that (a + b) + b = a + (b + b) for all a, b ∈ ℂ. This holds due to associativity:
theorem complex_addition_associative_ab (a b : ℂ) : (a + b) + b = a + (b + b) := by
  rw [Complex.add_assoc]

-- Prove that (a + b) + c = a + (b + c) for all a, b, c ∈ ℂ. This holds due to associativity:
theorem complex_addition_associative_abc (a b c : ℂ) : (a + b) + c = a + (b + c) := by
  exact Complex.add_assoc a b c
