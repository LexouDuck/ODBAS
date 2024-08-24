import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

-- Define a lemma in the context of Z/nZ
lemma b_add_two_a_eq_two_a (n : ℕ) (a b : ZMod n) : (b + (a + a)) = (a + a) ↔ b = 0 :=
begin
  -- Forward implication: assume b + (a + a) = a + a, prove b = 0
  intro h,
  -- Subtract (a + a) from both sides
  have h_sub : b = 0,
  { 
    -- Use the fact that b = b + (a + a) - (a + a) and simplify
    have : b = b + (a + a) - (a + a),
    { rw [h, add_sub_cancel] },
    -- Since b + (a + a) - (a + a) simplifies to b = 0
    exact ZMod.add_sub_cancel_left (a + a) b,
  },

  -- Backward implication: assume b = 0, prove b + (a + a) = a + a
  intro h,
  -- Substitute b = 0 into the equation
  rw h,
  -- Simplify the result
  exact add_comm a a,
end
