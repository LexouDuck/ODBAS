import Mathlib.Data.Complex.Basic

 variable (a b c : ℂ)

 def IsRightAddAbsorbingElement (z : ℂ) : Prop :=
  ∀ a : ℂ, a + z = z

 theorem no_right_add_absorbing_element : ¬ ∃ z : ℂ, IsRightAddAbsorbingElement z := by
  intro h
  rcases h with ⟨z, hz⟩
  have h1 : ∀ a : ℂ, a + z = z := hz
  have h2 : (0 : ℂ) + z = z := h1 0
  have h3 : (1 : ℂ) + z = z := h1 1
  have h4 : (1 : ℂ) + z - z = z - z := congr_arg (fun x => x - z) h3
  simp at h4
  have h5 : (1 : ℂ) = 0 := h4
  have h6 : (1 : ℂ) ≠ 0 := by norm_num
  exact False.elim (h6 h5)
