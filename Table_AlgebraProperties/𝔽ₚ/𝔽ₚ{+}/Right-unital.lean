import data.zmod.basic

-- Define the finite field 𝔽_p using ℤ/pℤ (zmod p in Lean)
def F_p (p : ℕ) [fact (nat.prime p)] := zmod p

variables {p : ℕ} [fact (nat.prime p)]

-- Define the property to be proved
theorem unique_additive_identity (a : F_p p) : ∃! e : F_p p, a + e = a :=
begin
  -- We need to show that there exists a unique element e such that a + e = a
  use 0, -- We propose that e = 0
  split,
  { -- First, show that a + 0 = a (existence)
    exact add_zero a,
  },
  { -- Second, show that if a + e = a, then e must be 0 (uniqueness)
    intros e h,
    calc
      e = 0 + e   : by rw zero_add e
      ... = (a + e) - a : by rw add_zero
      ... = (a + e) - a : by rw h
      ... = e + 0   : by rw add_zero
      ... = e       : by rw add_zero e,
  }
end
