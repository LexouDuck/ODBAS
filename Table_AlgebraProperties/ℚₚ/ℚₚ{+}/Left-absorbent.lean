import Mathlib.NumberTheory.Padics.PadicNumbers

open Padic

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

/-- A left additively absorbing element is an element `z` such that `z + a = z` for all `a`. -/
def IsLeftAddAbsorbingElement (z : ℚ_[p]) : Prop :=
  ∀ a : ℚ_[p], z + a = z

theorem no_left_add_absorbing_element : ¬ ∃ z : ℚ_[p], IsLeftAddAbsorbingElement z := by
  rintro ⟨z, hz⟩
  have h₀ : z + 0 = z := hz 0
  have h₁ : z + 1 = z := hz 1
  have h₂ : z + 1 - z = z - z := congrArg (· - z) h₁
  simp at h₂
  have : (1 : ℚ_[p]) ≠ 0 := by norm_cast; norm_num
  exact this h₂
