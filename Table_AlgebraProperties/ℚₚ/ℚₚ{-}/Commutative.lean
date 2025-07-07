import Mathlib.NumberTheory.Padics.PadicNumbers

variable (p : ℕ) [Fact (Nat.Prime p)]

def IsCommutative (op : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
  ∀ a b : ℚ_[p], op a b = op b a

theorem subtraction_is_not_commutative : ¬IsCommutative p (fun x y : ℚ_[p] => x - y) := by
  unfold IsCommutative
  intro h
  -- Counterexample with a = 1, b = 2
  let a : ℚ_[p] := 1
  let b : ℚ_[p] := 2
  -- From the assumption: 1 - 2 = 2 - 1 → -1 = 1
  have h1 : a - b = b - a := h a b
  -- Simplify both sides
  simp at h1
  norm_num at h1
  -- Now we have -1 = 1, which is false
  norm_num
  contradiction
