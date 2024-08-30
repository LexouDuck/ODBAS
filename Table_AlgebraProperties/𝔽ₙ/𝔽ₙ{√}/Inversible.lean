import Mathlib.Algebra.Field
import Mathlib.Data.Fintype.Basic

-- Define a finite field using Lean 4
def F : Type := ℚ

-- Define the field instance for `F`
instance : Field F :=
{ mul := λ a b, a * b,
  one := 1,
  mul_one := by simp,
  one_mul := by simp,
  mul_assoc := by simp,
  mul_comm := by simp,
  inv := λ a, a⁻¹,
  mul_left_inv := λ a, by simp,
  .. inferInstanceAs (CommRing F) }

-- Prove that an additive inverse exists
theorem additive_inverse_exists (a : F) : ∃ b : F, a + b = 0 :=
⟨-a, by simp⟩

-- Prove that a multiplicative inverse exists (for non-zero a)
theorem multiplicative_inverse_exists (a : F) (ha : a ≠ 0) : ∃ b : F, a * b = 1 :=
⟨a⁻¹, by simp⟩

end
