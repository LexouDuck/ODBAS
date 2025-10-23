import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic

variables (p : ℕ) (m : ℕ)
variables (b : ℕ)

def F_p : Type := ZMod ((p + 1) * m)

local notation "∘" => (· + ·) [mod (p + 1)]

lemma exists_a_of_b :
  ∃ (a : F_p), a = 0 ∧ (a ∘ a) ∘ b = a ∘ (a ∘ b) := by
  -- Introduce the element a
  use 0
  -- Simplify the goal to show that the equation holds when a = 0
  have h : (0 ∘ 0) ∘ b = 0 ∘ (0 ∘ b) := by
    simp [F_p]
  exact h

end
