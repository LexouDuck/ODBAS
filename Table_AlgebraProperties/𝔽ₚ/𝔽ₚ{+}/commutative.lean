import Mathlib.Data.Int.Basic

variable (p : ℕ)
variables (a b : ℕ)

def F_p {m : ℕ} : Type := ℤ / ((p + 1) * m)

local infixl:65 "∘" => (· + ·) [mod (p + 1)]

lemma commutativity (a b : F_p) : a ∘ b = b ∘ a := by
  unfold F_p
  simp only [← Int.coe_nat_add]
  rw [add_comm]

end
