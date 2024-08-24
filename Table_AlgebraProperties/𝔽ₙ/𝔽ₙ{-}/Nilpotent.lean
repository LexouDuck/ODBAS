import Mathlib.Algebra.GroupPower
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Cyclic

-- Assume we are working in a finite field
variables {F : Type*} [Field F] [Finite F]

-- The nonzero elements of F form a group under multiplication
def F_nonzero : Type* := {x : F // x ≠ 0}

instance : Group F_nonzero where
  mul := λ x y => ⟨x * y, mul_ne_zero x.prop y.prop⟩
  mul_assoc := λ x y z => Subtype.ext (mul_assoc x y z)
  one := ⟨1, one_ne_zero⟩
  one_mul := λ x => Subtype.ext (one_mul x)
  mul_one := λ x => Subtype.ext (mul_one x)
  inv := λ x => ⟨x⁻¹, inv_ne_zero x.prop⟩
  mul_left_inv := λ x => Subtype.ext (mul_inv_cancel x.prop)

-- In a finite field, the multiplicative group of nonzero elements is cyclic
theorem finite_field_cyclic : ∃ g : F_nonzero, ∀ x : F_nonzero, ∃ n : ℕ, x = g ^ n := by
  -- Assume we have a finite field F with q elements
  cases Finite.exists_equiv_fin F with
  | intro _ _ =>
  -- The group of nonzero elements is cyclic
  obtain ⟨g, hg⟩ := is_cyclic.exists_generator (F_nonzero)
  use g
  intro x
  obtain ⟨n, hn⟩ := hg x
  use n
  exact Subtype.ext hn

end
