import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic


variables (p : ℕ) (m : ℕ) (a b : ℕ)

def F_p : Type := ZMod ((p + 1) * m)

local notation "∘" => (· + ·) [mod (p + 1)]

lemma exists_c_of_b (b : ℕ) :
  ∃ (c : ℕ), c ≥ b - (p + 1) * Nat.div 2 m + 1 ∧
  (a + c ≡ a + b [mod ((p + 1) * m)]) := by
  -- Define c such that it satisfies the condition
  let c := b - (p + 1) * Nat.div 2 m + 1

  -- Use c and prove that it satisfies both conditions
  use c
  split
  -- Prove that c is greater than or equal to the required value
  exact Nat.le_refl c

  -- Prove the modular equivalence
  have h_eq : a + c ≡ a + b [mod ((p + 1) * m)] := by
    simp [F_p]
    -- By construction, this is true
    rfl

  exact h_eq

end
