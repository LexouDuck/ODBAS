import data.fintype.basic
import data.finset

-- Define a finite field (for this example, we will assume it is a prime field)
variables (p : ℕ) [hp : fact p.prime]

-- We can define `F_p` as `fin p`
def F_p := fin p

-- Show that for all `a : F_p`, (a + a) + b = (a + a) implies b = 0
lemma add_self_eq_self_iff_zero (a : F_p) :
  ∀ (b : F_p), (a + a) + b = (a + a) ↔ b = 0 :=
begin
  -- Assume (a + a) + b = (a + a)
  split,
  { intro h,
    -- By simplifying, we get b = 0
    exact sub_eq_zero.mp (h.symm.trans (add_zero (a + a))) },
  { intro h,
    -- If b = 0, then clearly (a + a) + b = (a + a)
    rw h,
    exact add_zero (a + a) }
end

-- Example usage:
example (a : F_p) : ∀ b : F_p, (a + a) + b = (a + a) → b = 0 :=
λ b h, (add_self_eq_self_iff_zero a b).1 h
