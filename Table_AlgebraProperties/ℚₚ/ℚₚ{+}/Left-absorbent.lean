import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a b c : ℚp p)

 def IsLeftAddAbsorbingElement (z : ℚp p) : Prop :=
  ∀ a : ℚp p, z + a = z

 theorem no_left_add_absorbing_element : ¬ ∃ z : ℚp p, IsLeftAddAbsorbingElement z := by
  intro h
  rcases h with ⟨z, hz⟩
  have h1 : z + 0 = z := hz 0  -- Take a = 0, then z + 0 = z
  have h2 : ∀ a : ℚp p, z + a = z := hz   --Let a = 0.
  have h3 : z + (1 : ℚp p) = z := h2 (1 : ℚp p)  --Substitute 1 for a in the original expression
  have h4 : z + 1 - z = z - z := congr_arg (fun x => x - z) h3
  simp at h4 -- Simplify, therefore, z+1 - z = 1 and z - z = 0
  have h5 : (1 : ℚp p) = 0 := h4

  have h6 : (1 : ℚp p) ≠ 0 := by
   norm_cast
   norm_num

  exact False.elim (h6 h5)
