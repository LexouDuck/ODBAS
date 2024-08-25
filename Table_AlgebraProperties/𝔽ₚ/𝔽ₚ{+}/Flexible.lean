import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Basic

variables p : ℕ
variables (a b : ℕ)

def F_p {m : ℕ} : Type := ℤ / ((p + 1) * m)

local infixl:65 "∘" => (· + ·) [mod (p + 1)]

lemma exists_b_of_p (p : ℕ) (m : ℕ) :
  ∃ (b : ℕ), b ≤ (p + 1) * (m / 2) - 1 ∧ (a + 2 * b) % ((p + 1) * m) = 0 := by
  have h_le : b ≤ (p + 1) * (m / 2) - 1 := Nat.le_refl _
  use b
  constructor
  · exact h_le
  · simp [F_p]

end
