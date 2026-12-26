import Mathlib.NumberTheory.Padics.PadicNumbers

variable {p : ℕ} [Fact (Nat.Prime p)] (a : ℚ_[p])

def IsAdditiveIdentity (e : ℚ_[p]) : Prop :=
  ∀ a : ℚ_[p], a + e = a ∧ e + a = a

theorem zero_is_additive_identity : IsAdditiveIdentity (0 : ℚ_[p]) := by
  unfold IsAdditiveIdentity
  intro a
  simp only [add_zero, zero_add]  -- Explicitly using the needed lemmas

theorem zero_is_additive_identity' : IsAdditiveIdentity (0 : ℚ_[p]) := by
  unfold IsAdditiveIdentity
  intro a
  constructor
  · exact add_zero a  -- Using the add_zero lemma directly
  · exact zero_add a  -- Using the zero_add lemma directly

theorem zero_is_additive_identity'' : IsAdditiveIdentity (0 : ℚ_[p]) :=
  fun a => ⟨add_zero a, zero_add a⟩  -- Point-free style with exact lemmas

example : a + 0 = a := add_zero a
example : 0 + a = a := zero_add a
