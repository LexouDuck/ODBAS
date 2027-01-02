import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sets.Opens
import Odbas
import Odbas.OpenSets
import Odbas.Terms

/-! (𝒪(ℝ), ∩) -/

namespace binary.open_sets.inter
open Odbas

theorem well_defined :
    Binary.WellDefined ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.wellDefined Bounded.meet

theorem closed :
    Binary.Closed ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.closed Bounded.meet

theorem unital :
    Binary.Unital ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.unital Bounded.meet

theorem left_inversible :
    ¬ Binary.LeftInversible ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.not_leftInversible Bounded.meet OpenSets.ne

theorem right_inversible :
    ¬ Binary.RightInversible ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.not_rightInversible Bounded.meet OpenSets.ne

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.not_weaklyInversible Bounded.meet OpenSets.ne

theorem uniquely_regular :
    Binary.UniquelyRegular ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.uniquelyRegular Bounded.meet

theorem left_cancellative :
    ¬ Binary.LeftCancellative ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.not_leftCancellative Bounded.meet OpenSets.ne

theorem right_cancellative :
    ¬ Binary.RightCancellative ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.not_rightCancellative Bounded.meet OpenSets.ne

theorem associative :
    Binary.Associative ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.associative Bounded.meet

theorem commutative :
    Binary.Commutative ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.commutative Bounded.meet

theorem centerless :
    ¬ Binary.Centerless ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.not_centerless Bounded.meet OpenSets.ne

theorem anticommutative :
    ¬ Binary.Anticommutative ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.not_anticommutative Bounded.meet OpenSets.ne

theorem left_anticommutative :
    ¬ Binary.LeftAnticommutative ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.not_leftAnticommutative Bounded.meet OpenSets.ne

theorem right_anticommutative :
    ¬ Binary.RightAnticommutative ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.not_rightAnticommutative Bounded.meet OpenSets.ne

theorem absorbant :
    Binary.Absorbant ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.absorbant Bounded.meet

theorem idempotent :
    Binary.Idempotent ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.idempotent Bounded.meet

theorem unipotent :
    ¬ Binary.Unipotent ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.not_unipotent Bounded.meet OpenSets.ne

theorem periodic :
    ¬ Binary.Periodic ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.not_periodic Bounded.meet OpenSets.ne

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.not_leftZeropotent Bounded.meet OpenSets.ne

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.not_rightZeropotent Bounded.meet OpenSets.ne

theorem left_unar :
    ¬ Binary.LeftUnar ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.not_leftUnar Bounded.meet OpenSets.ne

theorem right_unar :
    ¬ Binary.RightUnar ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.not_rightUnar Bounded.meet OpenSets.ne

theorem left_zero :
    ¬ Binary.LeftZero ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.not_leftZero Bounded.meet OpenSets.ne

theorem right_zero :
    ¬ Binary.RightZero ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.not_rightZero Bounded.meet OpenSets.ne

theorem left_autodistributive :
    Binary.LeftAutodistributive ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.leftAutodistributive Bounded.meet

theorem medial :
    Binary.Medial ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.medial Bounded.meet

theorem central :
    ¬ Binary.Central ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.not_central Bounded.meet OpenSets.ne

theorem functionally_complete :
    ¬ Binary.FunctionallyComplete ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Terms.not_complete_of (z := ⊥) (b := ⊤) (by simp) OpenSets.ne'

theorem rigid :
    ¬ Binary.Rigid ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Symmetries.not_rigid OpenSets.turned OpenSets.turned_turned (fun _ _ => rfl) OpenSets.turned_left

theorem left_divisible :
    ¬ Binary.LeftDivisible ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.not_leftDivisible Bounded.meet OpenSets.ne

theorem right_divisible :
    ¬ Binary.RightDivisible ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Bounded.not_rightDivisible Bounded.meet OpenSets.ne

theorem conservative :
    ¬ Binary.Conservative ((· ⊓ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun h => (h OpenSets.left OpenSets.right).elim (fun e => OpenSets.left_right (inf_eq_left.mp e)) fun e => OpenSets.right_left (inf_eq_right.mp e)

end binary.open_sets.inter
