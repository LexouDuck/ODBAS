import Mathlib.Algebra.Field.Basic

variables {F : Type} [Field F]

-- Define the lemma to check if the identity holds.
lemma identity_false (a b c : F) : (b * c) * a = (b * a) * (c * a) ↔ (a = 1 ∨ a = 0 ∨ b = 0 ∨ c = 0) :=
begin
  split,
  { -- Suppose (b * c) * a = (b * a) * (c * a), then show (a = 1 ∨ a = 0 ∨ b = 0 ∨ c = 0)
    intro h,
    by_cases ha : a = 0,
    { right, left, exact ha }, -- case a = 0
    by_cases ha1 : a = 1,
    { left, exact ha1 }, -- case a = 1
    by_cases hb : b = 0,
    { right, right, left, exact hb }, -- case b = 0
    by_cases hc : c = 0,
    { right, right, right, exact hc }, -- case c = 0
    -- Now assume a ≠ 0, a ≠ 1, b ≠ 0, c ≠ 0
    -- Let us derive a contradiction from the assumption that (b * c) * a = (b * a) * (c * a)
    have h₁ : (b * c) * a = b * c * a := by simp, -- simplify left side
    have h₂ : (b * a) * (c * a) = (b * c) * (a * a) := by ring, -- expand and regroup right side
    rw [h₁, h₂] at h,
    rw [mul_assoc b c a] at h,
    rw mul_comm at h,
    have h₃ : a * a = a := by { apply mul_right_cancel h, assumption },
    have h₄ : a * a = a := by rw [mul_comm a a, h₃],
    simp at h₄, contradiction }, -- contradiction because a ≠ 0, a ≠ 1, so a * a ≠ a 
  { -- Suppose (a = 1 ∨ a = 0 ∨ b = 0 ∨ c = 0), then show (b * c) * a = (b * a) * (c * a)
    intro h,
    cases h with ha h,
    { rw ha, ring }, -- case a = 1
    cases h with ha h,
    { rw ha, ring }, -- case a = 0
    cases h with hb hc,
    { rw hb, ring }, -- case b = 0
    { rw hc, ring }, -- case c = 0
  },
end
