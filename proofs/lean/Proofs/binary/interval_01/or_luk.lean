import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Radicable
import Odbas.RealSymmetries
import Odbas.Repeats
import Odbas.Symmetries
import Odbas.UnitInterval

/-! ([0;1], ⊕_Ł) -/

namespace binary.interval_01.or_luk
open Odbas Odbas.UnitInterval

theorem well_defined : Binary.WellDefined Odbas.UnitInterval.strongOr :=
  Absorbing.wellDefined strongOr_monoid

theorem closed : Binary.Closed Odbas.UnitInterval.strongOr := Absorbing.closed strongOr_monoid

theorem unital : Binary.Unital Odbas.UnitInterval.strongOr := Absorbing.unital strongOr_monoid

theorem left_unital : Binary.LeftUnital Odbas.UnitInterval.strongOr :=
  Absorbing.leftUnital strongOr_monoid

theorem right_unital : Binary.RightUnital Odbas.UnitInterval.strongOr :=
  Absorbing.rightUnital strongOr_monoid

theorem inversible : ¬ Binary.Inversible Odbas.UnitInterval.strongOr :=
  Absorbing.not_inversible strongOr_monoid ne.symm

theorem left_inversible : ¬ Binary.LeftInversible Odbas.UnitInterval.strongOr :=
  Absorbing.not_leftInversible strongOr_monoid ne.symm

theorem right_inversible : ¬ Binary.RightInversible Odbas.UnitInterval.strongOr :=
  Absorbing.not_rightInversible strongOr_monoid ne.symm

theorem weakly_inversible : ¬ Binary.WeaklyInversible Odbas.UnitInterval.strongOr :=
  Absorbing.not_weaklyInversible strongOr_monoid ne.symm

theorem regular : ¬ Binary.Regular Odbas.UnitInterval.strongOr :=
  Absorbing.not_regular strongOr_monoid strongOr_never

theorem uniquely_regular : ¬ Binary.UniquelyRegular Odbas.UnitInterval.strongOr :=
  Absorbing.not_uniquelyRegular strongOr_monoid strongOr_never

theorem left_cancellative : ¬ Binary.LeftCancellative Odbas.UnitInterval.strongOr :=
  Absorbing.not_leftCancellative strongOr_monoid ne.symm

theorem right_cancellative : ¬ Binary.RightCancellative Odbas.UnitInterval.strongOr :=
  Absorbing.not_rightCancellative strongOr_monoid ne.symm

theorem associative : Binary.Associative Odbas.UnitInterval.strongOr :=
  Absorbing.associative strongOr_monoid

theorem flexible : Binary.Flexible Odbas.UnitInterval.strongOr :=
  Absorbing.flexible strongOr_monoid

theorem commutative : Binary.Commutative Odbas.UnitInterval.strongOr :=
  Absorbing.commutative strongOr_monoid

theorem centerless : ¬ Binary.Centerless Odbas.UnitInterval.strongOr :=
  Absorbing.not_centerless strongOr_monoid ne.symm

theorem anticommutative : ¬ Binary.Anticommutative Odbas.UnitInterval.strongOr :=
  Absorbing.not_anticommutative strongOr_monoid ne.symm

theorem left_anticommutative : ¬ Binary.LeftAnticommutative Odbas.UnitInterval.strongOr :=
  Absorbing.not_leftAnticommutative strongOr_monoid ne.symm

theorem right_anticommutative : ¬ Binary.RightAnticommutative Odbas.UnitInterval.strongOr :=
  Absorbing.not_rightAnticommutative strongOr_monoid ne.symm

theorem absorbant : Binary.Absorbant Odbas.UnitInterval.strongOr :=
  Absorbing.absorbant strongOr_monoid

theorem left_absorbant : Binary.LeftAbsorbant Odbas.UnitInterval.strongOr :=
  Absorbing.leftAbsorbant strongOr_monoid

theorem right_absorbant : Binary.RightAbsorbant Odbas.UnitInterval.strongOr :=
  Absorbing.rightAbsorbant strongOr_monoid

theorem idempotent : ¬ Binary.Idempotent Odbas.UnitInterval.strongOr :=
  Absorbing.not_idempotent strongOr_monoid strongOr_half

theorem conservative : ¬ Binary.Conservative Odbas.UnitInterval.strongOr :=
  Absorbing.not_conservative strongOr_monoid strongOr_half

theorem unipotent : ¬ Binary.Unipotent Odbas.UnitInterval.strongOr :=
  Absorbing.not_unipotent strongOr_monoid ne.symm

theorem periodic : ¬ Binary.Periodic Odbas.UnitInterval.strongOr :=
  Absorbing.not_periodic strongOr_monoid ne.symm

theorem left_zeropotent : ¬ Binary.LeftZeropotent Odbas.UnitInterval.strongOr :=
  Absorbing.not_leftZeropotent strongOr_monoid ne.symm

theorem right_zeropotent : ¬ Binary.RightZeropotent Odbas.UnitInterval.strongOr :=
  Absorbing.not_rightZeropotent strongOr_monoid ne.symm

theorem left_unar : ¬ Binary.LeftUnar Odbas.UnitInterval.strongOr :=
  Absorbing.not_leftUnar strongOr_monoid ne.symm

theorem right_unar : ¬ Binary.RightUnar Odbas.UnitInterval.strongOr :=
  Absorbing.not_rightUnar strongOr_monoid ne.symm

theorem left_zero : ¬ Binary.LeftZero Odbas.UnitInterval.strongOr :=
  Absorbing.not_leftZero strongOr_monoid ne.symm

theorem right_zero : ¬ Binary.RightZero Odbas.UnitInterval.strongOr :=
  Absorbing.not_rightZero strongOr_monoid ne.symm

theorem left_autodistributive : ¬ Binary.LeftAutodistributive Odbas.UnitInterval.strongOr :=
  Absorbing.not_leftAutodistributive strongOr_monoid strongOr_half

theorem right_autodistributive : ¬ Binary.RightAutodistributive Odbas.UnitInterval.strongOr :=
  Absorbing.not_rightAutodistributive strongOr_monoid strongOr_half

theorem moufang : Binary.Moufang Odbas.UnitInterval.strongOr := Absorbing.moufang strongOr_monoid

theorem left_alternative : Binary.LeftAlternative Odbas.UnitInterval.strongOr :=
  Absorbing.leftAlternative strongOr_monoid

theorem right_alternative : Binary.RightAlternative Odbas.UnitInterval.strongOr :=
  Absorbing.rightAlternative strongOr_monoid

theorem left_semimedial : Binary.LeftSemimedial Odbas.UnitInterval.strongOr :=
  Absorbing.leftSemimedial strongOr_monoid

theorem right_semimedial : Binary.RightSemimedial Odbas.UnitInterval.strongOr :=
  Absorbing.rightSemimedial strongOr_monoid

theorem medial : Binary.Medial Odbas.UnitInterval.strongOr := Absorbing.medial strongOr_monoid

theorem jordan_identity : Binary.JordanIdentity Odbas.UnitInterval.strongOr :=
  Absorbing.jordanIdentity strongOr_monoid

theorem central : ¬ Binary.Central Odbas.UnitInterval.strongOr :=
  Absorbing.not_central strongOr_monoid ne.symm

theorem left_divisible : ¬ Binary.LeftDivisible Odbas.UnitInterval.strongOr :=
  Absorbing.not_leftDivisible strongOr_monoid ne.symm

theorem right_divisible : ¬ Binary.RightDivisible Odbas.UnitInterval.strongOr :=
  Absorbing.not_rightDivisible strongOr_monoid ne.symm

theorem torsion_free : Binary.TorsionFree Odbas.UnitInterval.strongOr :=
  by
  have unit := unital
  obtain ⟨e, n, _⟩ := unit
  obtain rfl : e = ⟨0, by norm_num⟩ := Subtype.ext (by
    have h := congrArg Subtype.val (n ⟨0, by norm_num⟩).1
    change min ((0 : ℝ) + e.1) 1 = 0 at h
    rw [zero_add, min_eq_left e.2.2] at h; exact h)
  exact Repeats.conical n fun a b h => Subtype.ext (by
    have h : min (a.1 + b.1) 1 = 0 := congrArg Subtype.val h
    show b.1 = 0
    rcases min_cases (a.1 + b.1) 1 with k | k <;> linarith [k.1, a.2.1, b.2.1])

theorem radicable : Binary.Radicable Odbas.UnitInterval.strongOr :=
  Radicable.strongOr

theorem rigid : Binary.Rigid Odbas.UnitInterval.strongOr :=
  Symmetries.unit_or

end binary.interval_01.or_luk
