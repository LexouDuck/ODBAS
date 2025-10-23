import Mathlib.Algebra.Field
import Mathlib.Data.Finset
import Mathlib.Data.Nat.Prime

-- Define our field
variable {p : ℕ} [hp : Fact (Nat.Prime p)]

-- Define a finite field `F_p`
instance : Field (Fin p) :=
  Field.of (Fin p) ⟨
    λ a b => Fin.mk (a.val / b.val) (Nat.mod_lt _ p.ne_zero),
    λ a b => by
      simp only [Fin.div_def, Fin.mk_eq_mk, Nat.div_eq_of_lt]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_of_le_of_lt _ (Nat.mod_lt _ p.ne_zero))
    ⟩

-- Proof that there exists a unique `x` such that `x / a = b`
lemma exists_unique_solution (a b : Fin p) (h : a.val ≠ 0) :
  ∃! x : Fin p, x / a = b :=
begin
  -- Since `Fin p` is a field, division is well-defined
  use b * a,
  split,
  -- To prove existence
  { simp only [Fin.div_def, Fin.mk_eq_mk],
    exact (Nat.mul_div_cancel_left _ h).symm },
  -- To prove uniqueness
  { intros x h_eq,
    -- Use the field property: if `x / a = b` then `x = b * a`
    have : x = b * a,
    { simp only [Fin.div_def, Fin.mk_eq_mk],
      exact (Nat.mul_div_cancel_left _ h).symm },
    -- We conclude `x` is the unique solution
    exact this }
end
