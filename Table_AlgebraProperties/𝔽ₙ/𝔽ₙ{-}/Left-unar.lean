import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Basic

-- Define a finite field F of size n
variables {F : Type*} [Field F] [Fintype F]

-- Define the theorem that if `a - b = a - c`, then `b = c`
theorem subtract_eq_iff_eq {a b c : F} (h : a - b = a - c) : b = c := by
  -- Start by rewriting the subtraction as addition with additive inverses
  have h_eq : a - b = a - c ↔ b = c :=
    Iff.intro
      (λ h, by
        -- Subtract `a` from both sides
        have h_sub : (a - b) - a = (a - c) - a := by exact h
        -- Simplify
        simp only [Nat.sub_sub, Nat.sub_self, Nat.zero_sub] at h_sub
        -- This simplifies to `-b = -c`
        exact neg_inj.mp h_sub
      )
      (λ h, by
        -- If `b = c`, then `a - b = a - c` by substitution
        rw [h]
      )

  -- Apply the equivalence
  exact h_eq.mp h

end
