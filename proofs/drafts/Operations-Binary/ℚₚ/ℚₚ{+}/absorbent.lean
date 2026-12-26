import Mathlib

variable (p : ℕ) [Fact (Nat.Prime p)]

def IsAddAbsorbingElement (p : ℕ) [Fact (Nat.Prime p)] (z : ℚ_[p]) : Prop :=
  ∀ a : ℚ_[p], a + z = z ∧ z + a = z

theorem no_add_absorbing_element : ¬ ∃ z : ℚ_[p], IsAddAbsorbingElement p z := by
  intro h
  rcases h with ⟨z, hz⟩
  have h1 : 0 + z = z := (hz 0).left --Let a = 0.
  have h2: ∀ (a : ℚ_[p]), a + z = z := fun a => (hz a).left
  have h3 : (1 : ℚ_[p]) + z = z := h2 1
  have h4 : 1 + z - z = z - z := congr_arg (fun x => x - z) h3 --Subtract z
  simp at h4
  have h5 : (1 : ℚ_[p]) = 0 := h4 --Therefore 1 = 0 which is impossible.
  have h6 : (1 : ℚ_[p]) ≠ 0 := one_ne_zero
  exact h6 h5
