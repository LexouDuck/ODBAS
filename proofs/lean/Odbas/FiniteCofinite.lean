import Mathlib.Order.BooleanSubalgebra
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Nat.Lattice
import Mathlib.Order.SymmDiff

/-! The sets of whole numbers that are finite, or that have all but finitely many of them. -/

namespace Odbas

def finiteOrCofinite : BooleanSubalgebra (Set ℕ) where
  carrier := {s | s.Finite ∨ sᶜ.Finite}
  supClosed' := by
    rintro a (h | h) b (k | k)
    · exact .inl (h.union k)
    · exact .inr (k.subset (Set.compl_subset_compl.mpr Set.subset_union_right))
    · exact .inr (h.subset (Set.compl_subset_compl.mpr Set.subset_union_left))
    · exact .inr (h.subset (Set.compl_subset_compl.mpr Set.subset_union_left))
  infClosed' := by
    rintro a (h | h) b (k | k)
    · exact .inl (h.subset Set.inter_subset_left)
    · exact .inl (h.subset Set.inter_subset_left)
    · exact .inl (k.subset Set.inter_subset_right)
    · exact .inr (by show ((a ∩ b)ᶜ).Finite; rw [Set.compl_inter]; exact h.union k)
  compl_mem' := by rintro a (h | h); exacts [.inr (by rwa [compl_compl]), .inl h]
  bot_mem' := .inl Set.finite_empty

/-- ⊔, ⊓, \\ and ᶜ are those of sets. -/
abbrev FiniteCofinite : Type := finiteOrCofinite

end Odbas
