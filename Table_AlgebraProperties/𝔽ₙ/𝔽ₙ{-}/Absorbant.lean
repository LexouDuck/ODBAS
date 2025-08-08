import Mathlib.Algebra.Field.Basic

variable {F : Type*} [Field F]

-- Absorbent property using subtraction as the operation
def absorbentSub (a z : F) : Prop :=
  a - z = z ∧ z - a = z

theorem exists_absorbent_z_sub (a : F) :
    (∃ z : F, absorbentSub a z) ↔ a = 0 := by
  constructor
  · -- We are given `z` such that `a - z = z` and `z - a = z`.
    -- We only need the second hypothesis, `h₂`.
    rintro ⟨z, ⟨_h₁, h₂⟩⟩
    -- The lemma `sub_eq_self` states that `x - y = x` is equivalent to `y = 0`.
    -- Applying this to `h₂ : z - a = z` directly gives `a = 0`.
    exact (sub_eq_self.mp h₂)
  · -- We assume `a = 0` and must provide a `z`.
    intro ha
    -- Let's try `z = 0`.
    use 0
    -- The goal becomes `absorbentSub 0 0`.
    -- Unfolding the definition, this is `0 - 0 = 0 ∧ 0 - 0 = 0`, which is true.
    -- `simp` can prove this automatically, using the hypothesis `ha : a = 0`.
    simp [absorbentSub, ha]
