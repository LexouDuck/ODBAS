import Mathlib.Data.ZMod.Basic

-- Define the finite field ℤ/pℤ
variables {p : ℕ} [p.prime]
def F_p := ZMod p

-- Prove the existence of the additive identity
theorem add_identity_exists : ∃! (e : F_p), ∀ (a : F_p), e + a = a :=
begin
  -- The candidate for the additive identity is 0
  use (0 : F_p),
  split,
  { 
    -- Prove that 0 + a = a for all a
    intro a,
    exact zero_add a,
  },
  {
    -- Prove that if e + a = a for all a, then e = 0
    intros e h,
    have h0 := h 0,
    rwa zero_add at h0,
  }
end
