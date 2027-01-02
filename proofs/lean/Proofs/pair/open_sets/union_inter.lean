import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sets.Opens
import Odbas
import Odbas.OpenSets

/-! (𝒪(ℝ), ∪, ∩) -/

namespace pair.open_sets.union_inter
open Odbas

theorem absorptive :
    Pair.Absorptive ((· ⊔ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) (· ⊓ ·) :=
  Bounded.Both.absorptive

theorem annihilating :
    Pair.Annihilating ((· ⊔ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) (· ⊓ ·) :=
  Bounded.Both.annihilating

theorem anticommutative :
    ¬ Pair.Anticommutative ((· ⊔ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) (· ⊓ ·) :=
  Bounded.Both.not_anticommutative OpenSets.ne

theorem non_zero_inversible :
    ¬ Pair.NonZeroInversible ((· ⊔ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) (· ⊓ ·) :=
  Bounded.Both.not_nonZeroInversible (OpenSets.single_ne_bot 0) (OpenSets.single_ne_top 0)

theorem non_trivial :
    Pair.NonTrivial ((· ⊔ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) (· ⊓ ·) :=
  ⟨⊥, ⊤, Bounded.join.neutral, Bounded.meet.neutral, OpenSets.ne'⟩

theorem left_distributive :
    Pair.LeftDistributive ((· ⊔ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) (· ⊓ ·) :=
  inf_sup_left

theorem right_distributive :
    Pair.RightDistributive ((· ⊔ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) (· ⊓ ·) :=
  fun _ _ _ => inf_sup_right _ _ _

theorem modular :
    Pair.Modular ((· ⊔ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) (· ⊓ ·) :=
  by
  intro a b c; simp [inf_sup_left, inf_left_comm, inf_comm]

theorem no_zero_divisors :
    ¬ Pair.NoZeroDivisors ((· ⊔ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) (· ⊓ ·) :=
  Bounded.Both.not_noZeroDivisors OpenSets.apart OpenSets.left_ne_bot OpenSets.right_ne_bot

theorem complemented :
    ¬ Pair.Complemented ((· ⊔ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) (· ⊓ ·) :=
  fun ⟨z, e, n, m, h⟩ => by
  obtain rfl := Bounded.only Bounded.join n
  obtain rfl := Bounded.only Bounded.meet m
  obtain ⟨b, t, d⟩ := h OpenSets.left
  have l : b ≤ OpenSets.right := OpenSets.not_left ▸ le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr d)
  exact OpenSets.both_ne (top_le_iff.mp (t.symm.le.trans (sup_le_sup_left l _)))

end pair.open_sets.union_inter
