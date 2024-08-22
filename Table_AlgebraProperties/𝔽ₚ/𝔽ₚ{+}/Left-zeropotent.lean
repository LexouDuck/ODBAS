import data.zmod.basic
import algebra.ring.basic

-- Open the finite field `zmod` namespace
open zmod

-- Define a lemma for the property in finite field ℤ/pℤ
lemma property_in_fp (p : ℕ) [fact (nat.prime p)] (a b : zmod p) :
  b + (a + a) = a + a ↔ b = 0 :=
begin
  split,
  { -- Prove that if b + (a + a) = a + a, then b = 0
    intro h,
    -- Subtract a + a from both sides
    have h_sub := congr_arg (λ x, x - (a + a)) h,
    simp only [add_sub_cancel] at h_sub,
    exact h_sub,
  },
  { -- Prove that if b = 0, then b + (a + a) = a + a
    intro h,
    -- Substitute b = 0 in the equation
    rw h,
    -- Simplify the equation
    exact zero_add (a + a),
  }
end
