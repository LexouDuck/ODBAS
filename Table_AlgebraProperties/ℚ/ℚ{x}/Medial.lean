import Mathlib.Data.Rat.Basic
import Mathlib.RingTheory.Basic

-- Show that the medial property holds for rational numbers:
-- (a * b) * (c * d) = (a * c) * (b * d)
example (a b c d : ℚ) : (a * b) * (c * d) = (a * c) * (b * d) := by
  -- Goal: (a * b) * (c * d) = (a * c) * (b * d)

  -- Apply the medial property (also known as the entropic law) for commutative rings:
  -- (a * b) * (c * d) = (a * c) * (b * d)
  -- mul_mul_mul_comm : ∀ (R : Type u) [CommSemiring R] (a b c d : R), a * b * (c * d) = a * c * (b * d)
  rw [mul_mul_mul_comm a b c d]

  -- Goal: (a * c) * (b * d) = (a * c) * (b * d)

  -- The goal is now an identity, so it is automatically proven.
  done

-- Show that the medial property holds for rational numbers:
-- (a * b) * (c * d) = (a * c) * (b * d)
-- Using associativity and commutativity instead of importing ring theory
example (a b c d : ℚ) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [mul_assoc, mul_comm b c, ← mul_assoc, mul_comm b a, mul_assoc, mul_comm a c]
  done
