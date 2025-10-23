import Mathlib.NumberTheory.Padics.PadicNumbers

variable {p : ℕ} [Fact (Nat.Prime p)]

def IsAdditiveIdentity (e : ℚ_[p]) : Prop :=
  ∀ a : ℚ_[p], a + e = a ∧ e + a = a

theorem zero_is_additive_identity : IsAdditiveIdentity (0 : ℚ_[p]) := by
  intro a
  simp only [add_zero, zero_add]

-- Alternative proofs
theorem zero_is_additive_identity' : IsAdditiveIdentity (0 : ℚ_[p]) := by
  intro a
  exact ⟨by simp, by simp⟩

theorem zero_is_additive_identity'' : IsAdditiveIdentity (0 : ℚ_[p]) :=
  fun a => ⟨add_zero a, zero_add a⟩

variable (a : ℚ_[p])
example : a + 0 = a := add_zero a
example : 0 + a = a := zero_add a
