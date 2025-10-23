import Mathlib.Data.Nat.Basic

namespace my_f_p

variable (p : ℕ)
variables (a b : ℕ)

def F_p {m : ℕ} : Type := ℤ / ((p + 1) * m)

local infixl:65 "∘" => (· + ·) [mod (p + 1)]

lemma inv_add_inv_cancel_left (a b : F_p) : a ∘ (b + b⁻¹) = a ∘ 0 := by
  unfold F_p
  simp only [← Int.coe_nat_add]
  rw [add_comm]
  rw [add_zero]

lemma comp_eq_inv_add_inv (a b : F_p) : a ∘ b = b⁻¹ ∘ a := by
  have h1 := inv_add_inv_cancel_left a b
  have h2 := inv_add_inv_cancel_left b a
  simp only [← Int.coe_nat_add]
  rw [h1]
  rw [h2]

end my_f_p
