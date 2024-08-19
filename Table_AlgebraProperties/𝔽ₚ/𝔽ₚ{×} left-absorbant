import data.zmod.basic

-- Let's assume p is a prime number
variables {p : ℕ} [fact p.prime]

-- zmod p is the field 𝔽ₚ
def Fp := zmod p

-- The statement we want to prove:
-- For any z and a in Fp, if z * a = z, then z = 0 or a = 1
theorem mul_eq_self_iff (z a : Fp) : z * a = z ↔ z = 0 ∨ a = 1 :=
begin
  split,
  -- Case 1: Assume z * a = z, and prove that z = 0 or a = 1
  intro h,
  by_cases hz : z = 0,
  -- Subcase 1: z = 0
  { left, exact hz, },
  -- Subcase 2: z ≠ 0
  { right,
    -- Divide both sides by z, using the fact that z ≠ 0
    have h_div : a = 1 := by rw [← mul_one z, ← h, mul_inv_cancel hz, mul_one],
    exact h_div, },
  -- Case 2: Assume z = 0 or a = 1, and prove that z * a = z
  rintro (hz | ha),
  -- Subcase 1: z = 0
  { rw [hz, zero_mul], },
  -- Subcase 2: a = 1
  { rw [ha, mul_one], },
end
