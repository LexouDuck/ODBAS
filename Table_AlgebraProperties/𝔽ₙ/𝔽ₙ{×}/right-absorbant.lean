import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Basic

open Classical

variable {n : ℕ} [Fact (0 < n)]

-- Define units in `zmod n` (integers modulo n)
def unitsModN : Type := Units (ZMod n)

-- Define a proposition that says there exists a `z` in `S` such that `a * z = z`.
lemma exists_z_in_s (a : unitsModN) (S : Set unitsModN) :
  (∃ z ∈ S, a * z = z) ↔ a = 1 := by
  constructor
  · -- First, let's prove that if such a `z` exists, then `a = 1`
    intro h
    rcases h with ⟨z, hzS, hz⟩
    -- Multiply both sides of the equation `a * z = z` by `z⁻¹`
    calc
      a = a * (z * z⁻¹) := by rw [mul_inv_self]
      _ = (a * z) * z⁻¹ := by rw [mul_assoc]
      _ = z * z⁻¹       := by rw [hz]
      _ = 1             := mul_inv_self z
  · -- Now let's prove that if `a = 1`, then for any `z` in `S`, `a * z = z`
    intro ha
    use 1  -- We can take `z = 1` because 1 is always a unit
    simp [ha]
    exact ⟨S, rfl⟩
end
