import field_theory.finite.basic

-- Define the finite field 𝔽ₚ where p is prime
variables {p : ℕ} [fact p.prime]

-- Let 𝔽ₚ be the finite field with p elements
def Fp := zmod p

-- Let a be a nonzero element of 𝔽ₚ
variables (a : Fp)

-- The identity element in the multiplicative group is 1
lemma exists_inverse :
  ∃ (a_inv : Fp), a * a_inv = 1 ∧ a_inv * a = 1 :=
begin
  -- If a ≠ 0, then a has a multiplicative inverse in 𝔽ₚ
  have h : a ≠ 0 := by simp [zmod.nontrivial],
  use a⁻¹,
  -- Prove that a * a⁻¹ = 1 and a⁻¹ * a = 1
  split,
  { exact mul_inv_cancel h },
  { exact inv_mul_cancel h },
end
