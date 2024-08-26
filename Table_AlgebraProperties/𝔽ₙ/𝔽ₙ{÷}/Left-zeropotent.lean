import Mathlib.Algebra.Field
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Real.Basic

open_locale classical
open_locale field

variables {F : Type*} [Field F]

-- Define the statement we want to prove
theorem division_equivalence {a z : F} :
  (a / z = z) → (z = a / z) → (a = 1) ∧ (z = 1 ∨ z = -1) :=
begin
  intros h1 h2,
  
  -- From a / z = z, we get a = z * z
  have h_eq1 : a = z * z,
  { rw [div_eq_mul_inv] at h1,
    exact h1 },

  -- From z = a / z, we get z^2 = a
  have h_eq2 : z * z = a,
  { rw [div_eq_mul_inv] at h2,
    exact h2 },

  -- Equate both expressions for a
  have : a = 1,
  { rw [h_eq1, h_eq2],
    exact mul_self_eq_one_iff.mpr (by simp [h_eq1]) },

  -- Conclude that z must be 1 or -1
  have : z = 1 ∨ z = -1,
  { rw [← h_eq2, mul_self_eq_one_iff],
    exact ⟨h_eq2, h1⟩ },

  -- Combine the results
  exact ⟨this, this⟩,
end
