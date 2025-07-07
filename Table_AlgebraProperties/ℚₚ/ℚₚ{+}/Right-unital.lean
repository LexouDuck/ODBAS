import Mathlib.NumberTheory.Padics.PadicNumbers

variable {p : ℕ} [Fact (Nat.Prime p)] (a : ℚ_[p])

def IsRightAdditiveIdentity (e : ℚ_[p]) : Prop :=
  ∀ a : ℚ_[p], a + e = a

theorem zero_is_right_additive_identity : IsRightAdditiveIdentity (0 : ℚ_[p]) := by
  unfold IsRightAdditiveIdentity
  intro a
  simp -- Simplifies a + 0 to a

def IsLeftAdditiveIdentity (e : ℚ_[p]) : Prop :=
  ∀ a : ℚ_[p], e + a = a

theorem right_implies_left (h : IsRightAdditiveIdentity (0 : ℚ_[p])) :
    IsLeftAdditiveIdentity (0 : ℚ_[p]) := by
  unfold IsLeftAdditiveIdentity
  intro a
  rw [add_comm, h a]

theorem zero_is_left_additive_identity : IsLeftAdditiveIdentity (0 : ℚ_[p]) := by
  intro a
  simp -- Simplifies 0 + a to a
