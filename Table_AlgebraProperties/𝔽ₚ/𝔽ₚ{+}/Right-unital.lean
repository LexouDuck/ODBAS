import Mathlib.Data.ZMod.Basic

-- Define the finite field 𝔽_p using ℤ/pℤ (zmod p in Lean)
def Fp (p : ℕ) [Fact (Nat.Prime p)] := ZMod p

variable {p : ℕ} [Fact (Nat.Prime p)]

-- Define the property to be proved
theorem unique_additive_identity (a : Fp p) : ∃! e : Fp p, a + e = a :=
begin
  -- We need to show that there exists a unique element e such that a + e = a
  use 0, -- We propose that e = 0
  split,
  { -- First, show that a + 0 = a (existence)
    exact add_zero a,
  },
  { -- Second, show that if a + e = a, then e must be 0 (uniqueness)
    intro e,
    intro h,
    have h₁ : a + e = a := h,
    have h₂ : e = 0 := by
    { rw [←add_zero e] at h₁,
      rw [zero_add, ←h₁, add_zero],
    },
    exact h₂,
  }
end
