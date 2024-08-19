import data.zmod.basic  -- For modular arithmetic (Z/nZ)

-- Define a lemma in the context of Z/nZ
lemma b_add_two_a_eq_two_a (n : ℕ) (a b : zmod n) : (b + (a + a)) = (a + a) ↔ b = 0 :=
begin


  -- Forward implication: assume b + (a + a) = a + a, prove b = 0
  assume h,
  -- Subtract (a + a) from both sides
  have h_sub : b = b + (a + a) - (a + a), by rw [h, add_sub_cancel],
  -- Simplify the right side to get b = 0
  exact (zmod.add_sub_cancel_left (a + a) b).symm,

  -- Backward implication: assume b = 0, prove b + (a + a) = a + a
  assume h,
  -- Substitute b = 0 into the equation
  rw h,
  -- Simplify the result
  exact add_comm a a,
end
