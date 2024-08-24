import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Mod.Basic

-- Define the statement we're interested in.
theorem subtraction_modulo_equivalence (n : ℕ) (a b c : ℕ) (h : n > 0) :
  (a - b) % n = (a - c) % n → b % n = c % n :=
begin
  intro h_eq,
  -- Use the fact that equality of modular reductions implies equality of the arguments modulo n
  have : (a - b) % n = (a - c) % n → (b % n = c % n) :=
  begin
    intro h_eq,
    -- Subtract (a - a) from both sides and simplify
    have h : ((a - b) - (a - c)) % n = 0,
    { rw [← h_eq, Nat.sub_sub_cancel_left],
      simp only [Nat.mod_sub_mod, Nat.sub_sub_cancel_left] },
    -- Since (a - b - (a - c)) = c - b
    have h' : (a - b) - (a - c) = c - b := by
      rw [Nat.sub_sub_cancel_left],
    -- Use the fact that (c - b) % n = 0 implies b % n = c % n
    exact Nat.mod_eq_zero_iff_dvd.mp (h.symm.trans (Nat.dvd_of_mod_eq_zero h')),
  end,
  -- Apply the lemma
  exact this h_eq,
end
