import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a b c : ℚp p)
 def IsAddAbsorbingElement (z : ℚp p) : Prop :=
  ∀ a : ℚp p, a + z = z ∧ z + a = z

 theorem no_add_absorbing_element : ¬ ∃ z : ℚp p, IsAddAbsorbingElement z := by
  intro h
  rcases h with ⟨z, hz⟩
  have h1 : 0 + z = z := (hz 0).left   --Let a = 0.
  have h2: ∀ (a : ℚp p), a + z = z := fun a => (hz a).left
  have h3 : (1 : ℚp p) + z = z := h2 1

  have h4 : 1 + z - z = z - z := congr_arg (fun x => x - z) h3 --Subtract z
  simp at h4
  have h5 : (1 : ℚp p) = 0 := h4  --Therefore 1 = 0 which is impossible.

  have h6 : (1 : ℚp p) ≠ 0 := by
   norm_cast
   norm_num

  exact False.elim (h6 h5)
