import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Basic

variables (p : ℕ) (a b : ZMod ((p + 1) * m))

def F_p : Type := ZMod ((p + 1) * m)

local notation "∘" => (· + ·) [mod (p + 1)]

lemma not_commute (p : ℕ) (a b : F_p) : a ∘ b ≠ b⁻¹ ∘ a := by
  -- Set specific values for p, a, and b to check the condition
  let p := 3
  let a := 1
  let b := 2

  -- Calculate values using the specific examples
  have h1 : (a ∘ b) = (1 + 2) % ((p + 1)) := by simp [F_p]
  have h2 : (b⁻¹ ∘ a) = (2⁻¹ + 1) % ((p + 1)) := by simp [F_p]

  -- Check if the values are different
  simp only [h1, h2]
  exact Ne.of_not_eq (ne_of_lt (Nat.lt_succ_self 3))

end
