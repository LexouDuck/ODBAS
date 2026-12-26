import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset

-- Define a finite field (for this example, we will assume it is a prime field)
variables (p : ℕ) [hp : Fact (Nat.Prime p)]

-- We can define `F_p` as `Fin p`
def Fp := Fin p

-- Show that for all `a : Fp`, (a + a) + b = (a + a) implies b = 0
lemma add_self_eq_self_iff_zero (a : Fp) :
  ∀ (b : Fp), (a + a) + b = (a + a) ↔ b = 0 :=
begin
  -- Assume (a + a) + b = (a + a)
  split,
  { intro h,
    -- By simplifying, we get b = 0
    exact (h.symm.trans (add_zero (a + a))).sub_eq_zero },
  { intro h,
    -- If b = 0, then clearly (a + a) + b = (a + a)
    rw h,
    exact add_zero (a + a) }
end

-- Example usage:
example (a : Fp) : ∀ b : Fp, (a + a) + b = (a + a) → b = 0 :=
λ b h, (add_self_eq_self_iff_zero a b).1 h


end
