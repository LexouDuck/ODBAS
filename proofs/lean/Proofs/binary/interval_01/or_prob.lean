import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.NearMisses
import Odbas.Radicable
import Odbas.RealSymmetries
import Odbas.Repeats
import Odbas.Symmetries
import Odbas.UnitInterval

/-! ([0;1], ∨_P) -/

namespace binary.interval_01.or_prob
open Odbas Odbas.UnitInterval

theorem well_defined : Binary.WellDefined Odbas.UnitInterval.probOr :=
  Absorbing.wellDefined probOr_monoid

theorem closed : Binary.Closed Odbas.UnitInterval.probOr := Absorbing.closed probOr_monoid

theorem unital : Binary.Unital Odbas.UnitInterval.probOr := Absorbing.unital probOr_monoid

theorem left_unital : Binary.LeftUnital Odbas.UnitInterval.probOr :=
  Absorbing.leftUnital probOr_monoid

theorem right_unital : Binary.RightUnital Odbas.UnitInterval.probOr :=
  Absorbing.rightUnital probOr_monoid

theorem inversible : ¬ Binary.Inversible Odbas.UnitInterval.probOr :=
  Absorbing.not_inversible probOr_monoid ne.symm

theorem left_inversible : ¬ Binary.LeftInversible Odbas.UnitInterval.probOr :=
  Absorbing.not_leftInversible probOr_monoid ne.symm

theorem right_inversible : ¬ Binary.RightInversible Odbas.UnitInterval.probOr :=
  Absorbing.not_rightInversible probOr_monoid ne.symm

theorem weakly_inversible : ¬ Binary.WeaklyInversible Odbas.UnitInterval.probOr :=
  Absorbing.not_weaklyInversible probOr_monoid ne.symm

theorem regular : ¬ Binary.Regular Odbas.UnitInterval.probOr :=
  Absorbing.not_regular probOr_monoid probOr_never

theorem uniquely_regular : ¬ Binary.UniquelyRegular Odbas.UnitInterval.probOr :=
  Absorbing.not_uniquelyRegular probOr_monoid probOr_never

theorem left_cancellative : ¬ Binary.LeftCancellative Odbas.UnitInterval.probOr :=
  Absorbing.not_leftCancellative probOr_monoid ne.symm

theorem left_cancellative_except : Binary.Except.LeftCancellative Odbas.UnitInterval.probOr ⟨1, by norm_num⟩ :=
  fun _ _ _ h _ _ => probOr_cancel h

theorem right_cancellative : ¬ Binary.RightCancellative Odbas.UnitInterval.probOr :=
  Absorbing.not_rightCancellative probOr_monoid ne.symm

theorem right_cancellative_except :
    Binary.Except.RightCancellative Odbas.UnitInterval.probOr ⟨1, by norm_num⟩ :=
  fun a b c h _ _ k => probOr_cancel h <| by
  rw [probOr_monoid.commutative a, probOr_monoid.commutative a, k]

theorem associative : Binary.Associative Odbas.UnitInterval.probOr :=
  Absorbing.associative probOr_monoid

theorem flexible : Binary.Flexible Odbas.UnitInterval.probOr := Absorbing.flexible probOr_monoid

theorem commutative : Binary.Commutative Odbas.UnitInterval.probOr :=
  Absorbing.commutative probOr_monoid

theorem centerless : ¬ Binary.Centerless Odbas.UnitInterval.probOr :=
  Absorbing.not_centerless probOr_monoid ne.symm

theorem anticommutative : ¬ Binary.Anticommutative Odbas.UnitInterval.probOr :=
  Absorbing.not_anticommutative probOr_monoid ne.symm

theorem left_anticommutative : ¬ Binary.LeftAnticommutative Odbas.UnitInterval.probOr :=
  Absorbing.not_leftAnticommutative probOr_monoid ne.symm

theorem right_anticommutative : ¬ Binary.RightAnticommutative Odbas.UnitInterval.probOr :=
  Absorbing.not_rightAnticommutative probOr_monoid ne.symm

theorem absorbant : Binary.Absorbant Odbas.UnitInterval.probOr :=
  Absorbing.absorbant probOr_monoid

theorem left_absorbant : Binary.LeftAbsorbant Odbas.UnitInterval.probOr :=
  Absorbing.leftAbsorbant probOr_monoid

theorem right_absorbant : Binary.RightAbsorbant Odbas.UnitInterval.probOr :=
  Absorbing.rightAbsorbant probOr_monoid

theorem idempotent : ¬ Binary.Idempotent Odbas.UnitInterval.probOr :=
  Absorbing.not_idempotent probOr_monoid probOr_half

theorem conservative : ¬ Binary.Conservative Odbas.UnitInterval.probOr :=
  Absorbing.not_conservative probOr_monoid probOr_half

theorem unipotent : ¬ Binary.Unipotent Odbas.UnitInterval.probOr :=
  Absorbing.not_unipotent probOr_monoid ne.symm

theorem periodic : ¬ Binary.Periodic Odbas.UnitInterval.probOr :=
  Absorbing.not_periodic probOr_monoid ne.symm

theorem left_zeropotent : ¬ Binary.LeftZeropotent Odbas.UnitInterval.probOr :=
  Absorbing.not_leftZeropotent probOr_monoid ne.symm

theorem right_zeropotent : ¬ Binary.RightZeropotent Odbas.UnitInterval.probOr :=
  Absorbing.not_rightZeropotent probOr_monoid ne.symm

theorem left_unar : ¬ Binary.LeftUnar Odbas.UnitInterval.probOr :=
  Absorbing.not_leftUnar probOr_monoid ne.symm

theorem right_unar : ¬ Binary.RightUnar Odbas.UnitInterval.probOr :=
  Absorbing.not_rightUnar probOr_monoid ne.symm

theorem left_zero : ¬ Binary.LeftZero Odbas.UnitInterval.probOr :=
  Absorbing.not_leftZero probOr_monoid ne.symm

theorem right_zero : ¬ Binary.RightZero Odbas.UnitInterval.probOr :=
  Absorbing.not_rightZero probOr_monoid ne.symm

theorem left_autodistributive : ¬ Binary.LeftAutodistributive Odbas.UnitInterval.probOr :=
  Absorbing.not_leftAutodistributive probOr_monoid probOr_half

theorem right_autodistributive : ¬ Binary.RightAutodistributive Odbas.UnitInterval.probOr :=
  Absorbing.not_rightAutodistributive probOr_monoid probOr_half

theorem moufang : Binary.Moufang Odbas.UnitInterval.probOr := Absorbing.moufang probOr_monoid

theorem left_alternative : Binary.LeftAlternative Odbas.UnitInterval.probOr :=
  Absorbing.leftAlternative probOr_monoid

theorem right_alternative : Binary.RightAlternative Odbas.UnitInterval.probOr :=
  Absorbing.rightAlternative probOr_monoid

theorem left_semimedial : Binary.LeftSemimedial Odbas.UnitInterval.probOr :=
  Absorbing.leftSemimedial probOr_monoid

theorem right_semimedial : Binary.RightSemimedial Odbas.UnitInterval.probOr :=
  Absorbing.rightSemimedial probOr_monoid

theorem medial : Binary.Medial Odbas.UnitInterval.probOr := Absorbing.medial probOr_monoid

theorem jordan_identity : Binary.JordanIdentity Odbas.UnitInterval.probOr :=
  Absorbing.jordanIdentity probOr_monoid

theorem central : ¬ Binary.Central Odbas.UnitInterval.probOr :=
  Absorbing.not_central probOr_monoid ne.symm

theorem left_divisible : ¬ Binary.LeftDivisible Odbas.UnitInterval.probOr :=
  Absorbing.not_leftDivisible probOr_monoid ne.symm

theorem right_divisible : ¬ Binary.RightDivisible Odbas.UnitInterval.probOr :=
  Absorbing.not_rightDivisible probOr_monoid ne.symm

theorem torsion_free : Binary.TorsionFree Odbas.UnitInterval.probOr :=
  by
  have unit := unital
  obtain ⟨e, n, _⟩ := unit
  obtain rfl : e = ⟨0, by norm_num⟩ := Subtype.ext (by
    have h := congrArg Subtype.val (n ⟨0, by norm_num⟩).1
    change (0 : ℝ) + e.1 - (0 : ℝ) * e.1 = 0 at h
    linarith)
  exact Repeats.conical n fun a b h => Subtype.ext (by
    have h : a.1 + b.1 - a.1 * b.1 = 0 := congrArg Subtype.val h
    show b.1 = 0
    nlinarith [mul_nonneg a.2.1 (sub_nonneg.mpr b.2.2), b.2.1])

theorem radicable : Binary.Radicable Odbas.UnitInterval.probOr :=
  Radicable.probOr

theorem rigid : ¬ Binary.Rigid Odbas.UnitInterval.probOr :=
  Symmetries.unit_probOr

end binary.interval_01.or_prob
