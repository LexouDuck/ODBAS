import Mathlib.Data.Complex.Basic


-- A magma (S, *) is medial (or entropic) if (x * y) * (z * w) = (x * z) * (y * w) for all x, y, z, w ∈ S.
--   It is also equivalent to (x * y) * (z * w) = (x * w) * (y * z)


-- (a + b) + (c + d) = (a + c) + (b + d)
-- or
-- (a + b) + (c + d) = (a + d) + (b + c)


-- Prove that complex addition is medial: (a + b) + (c + d) = (a + c) + (b + d)
theorem complex_addition_medial (a b c d : ℂ) : (a + b) + (c + d) = (a + c) + (b + d) := by
  -- Goal: (a + b) + (c + d) = (a + c) + (b + d)
  rw [Complex.add_assoc] -- a + (b + (c + d)) = (a + c) + (b + d)
  rw [Complex.add_comm b] -- a + (c + b + d) = (a + c) + (b + d)
  rw [Complex.add_assoc] -- (a + c) + (b + d) = (a + c) + (b + d)
  --show medial

-- Prove that complex addition is medial: (a + b) + (c + d) = (a + d) + (b + c)
theorem complex_addition_medial2 (a b c d : ℂ) : (a + b) + (c + d) = (a + d) + (b + c) := by
  -- Goal: (a + b) + (c + d) = (a + d) + (b + c)
  rw [Complex.add_assoc] -- a + (b + (c + d)) = (a + d) + (b + c)
  rw [Complex.add_comm b] -- a + (c + b + d) = (a + d) + (b + c)
  rw [Complex.add_assoc] -- (a + c) + (b + d) = (a + d) + (b + c)
  rw [Complex.add_comm c] -- (a + d) + (b + c) = (a + d) + (b + c)
  --show medial

-- Prove that (a + b) + b = a + (b + b) for all a, b ∈ ℂ. This holds due to associativity:
theorem complex_addition_associative_ab (a b : ℂ) : (a + b) + b = a + (b + b) := by
  rw [Complex.add_assoc]

-- Prove that (a + b) + c = a + (b + c) for all a, b, c ∈ ℂ. This holds due to associativity:
theorem complex_addition_associative_abc (a b c : ℂ) : (a + b) + c = a + (b + c) := by
  exact Complex.add_assoc a b c
