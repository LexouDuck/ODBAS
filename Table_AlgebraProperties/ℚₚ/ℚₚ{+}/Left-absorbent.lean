import Mathlib.NumberTheory.Padics.PadicNumbers

variable {p : ℕ} [Fact (Nat.Prime p)]

def IsLeftAddAbsorbingElement (z : ℚ_[p]) : Prop :=
  ∀ a : ℚ_[p], z + a = z

theorem no_left_add_absorbing_element : ¬ ∃ z : ℚ_[p], IsLeftAddAbsorbingElement z := by
  intro h
  rcases h with ⟨z, hz⟩
  have h1 : z + 0 = z := hz 0  -- Take a = 0, then z + 0 = z
  have h3 : z + 1 = z := hz 1  -- Substitute 1 for a
  have h4 : z + 1 - z = z - z := congrArg (fun x => x - z) h3
  simp at h4 -- Simplify to 1 = 0
  have h6 : (1 : ℚ_[p]) ≠ 0 := by
    norm_cast
    norm_num
  exact h6 h4
