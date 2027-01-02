import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Radicable
import Odbas.RealSymmetries
import Odbas.Repeats
import Odbas.Symmetries
import Odbas.UnitInterval

/-! ([0;1], ⊗_Ł) -/

namespace binary.interval_01.and_luk
open Odbas Odbas.UnitInterval

theorem well_defined : Binary.WellDefined Odbas.UnitInterval.strongAnd :=
  Absorbing.wellDefined strongAnd_monoid

theorem closed : Binary.Closed Odbas.UnitInterval.strongAnd := Absorbing.closed strongAnd_monoid

theorem unital : Binary.Unital Odbas.UnitInterval.strongAnd := Absorbing.unital strongAnd_monoid

theorem left_unital : Binary.LeftUnital Odbas.UnitInterval.strongAnd :=
  Absorbing.leftUnital strongAnd_monoid

theorem right_unital : Binary.RightUnital Odbas.UnitInterval.strongAnd :=
  Absorbing.rightUnital strongAnd_monoid

theorem inversible : ¬ Binary.Inversible Odbas.UnitInterval.strongAnd :=
  Absorbing.not_inversible strongAnd_monoid ne

theorem left_inversible : ¬ Binary.LeftInversible Odbas.UnitInterval.strongAnd :=
  Absorbing.not_leftInversible strongAnd_monoid ne

theorem right_inversible : ¬ Binary.RightInversible Odbas.UnitInterval.strongAnd :=
  Absorbing.not_rightInversible strongAnd_monoid ne

theorem weakly_inversible : ¬ Binary.WeaklyInversible Odbas.UnitInterval.strongAnd :=
  Absorbing.not_weaklyInversible strongAnd_monoid ne

theorem regular : ¬ Binary.Regular Odbas.UnitInterval.strongAnd :=
  Absorbing.not_regular strongAnd_monoid strongAnd_never

theorem uniquely_regular : ¬ Binary.UniquelyRegular Odbas.UnitInterval.strongAnd :=
  Absorbing.not_uniquelyRegular strongAnd_monoid strongAnd_never

theorem left_cancellative : ¬ Binary.LeftCancellative Odbas.UnitInterval.strongAnd :=
  Absorbing.not_leftCancellative strongAnd_monoid ne

theorem right_cancellative : ¬ Binary.RightCancellative Odbas.UnitInterval.strongAnd :=
  Absorbing.not_rightCancellative strongAnd_monoid ne

theorem associative : Binary.Associative Odbas.UnitInterval.strongAnd :=
  Absorbing.associative strongAnd_monoid

theorem flexible : Binary.Flexible Odbas.UnitInterval.strongAnd :=
  Absorbing.flexible strongAnd_monoid

theorem commutative : Binary.Commutative Odbas.UnitInterval.strongAnd :=
  Absorbing.commutative strongAnd_monoid

theorem centerless : ¬ Binary.Centerless Odbas.UnitInterval.strongAnd :=
  Absorbing.not_centerless strongAnd_monoid ne

theorem anticommutative : ¬ Binary.Anticommutative Odbas.UnitInterval.strongAnd :=
  Absorbing.not_anticommutative strongAnd_monoid ne

theorem left_anticommutative : ¬ Binary.LeftAnticommutative Odbas.UnitInterval.strongAnd :=
  Absorbing.not_leftAnticommutative strongAnd_monoid ne

theorem right_anticommutative : ¬ Binary.RightAnticommutative Odbas.UnitInterval.strongAnd :=
  Absorbing.not_rightAnticommutative strongAnd_monoid ne

theorem absorbant : Binary.Absorbant Odbas.UnitInterval.strongAnd :=
  Absorbing.absorbant strongAnd_monoid

theorem left_absorbant : Binary.LeftAbsorbant Odbas.UnitInterval.strongAnd :=
  Absorbing.leftAbsorbant strongAnd_monoid

theorem right_absorbant : Binary.RightAbsorbant Odbas.UnitInterval.strongAnd :=
  Absorbing.rightAbsorbant strongAnd_monoid

theorem idempotent : ¬ Binary.Idempotent Odbas.UnitInterval.strongAnd :=
  Absorbing.not_idempotent strongAnd_monoid strongAnd_half

theorem conservative : ¬ Binary.Conservative Odbas.UnitInterval.strongAnd :=
  Absorbing.not_conservative strongAnd_monoid strongAnd_half

theorem unipotent : ¬ Binary.Unipotent Odbas.UnitInterval.strongAnd :=
  Absorbing.not_unipotent strongAnd_monoid ne

theorem periodic : ¬ Binary.Periodic Odbas.UnitInterval.strongAnd :=
  Absorbing.not_periodic strongAnd_monoid ne

theorem left_zeropotent : ¬ Binary.LeftZeropotent Odbas.UnitInterval.strongAnd :=
  Absorbing.not_leftZeropotent strongAnd_monoid ne

theorem right_zeropotent : ¬ Binary.RightZeropotent Odbas.UnitInterval.strongAnd :=
  Absorbing.not_rightZeropotent strongAnd_monoid ne

theorem left_unar : ¬ Binary.LeftUnar Odbas.UnitInterval.strongAnd :=
  Absorbing.not_leftUnar strongAnd_monoid ne

theorem right_unar : ¬ Binary.RightUnar Odbas.UnitInterval.strongAnd :=
  Absorbing.not_rightUnar strongAnd_monoid ne

theorem left_zero : ¬ Binary.LeftZero Odbas.UnitInterval.strongAnd :=
  Absorbing.not_leftZero strongAnd_monoid ne

theorem right_zero : ¬ Binary.RightZero Odbas.UnitInterval.strongAnd :=
  Absorbing.not_rightZero strongAnd_monoid ne

theorem left_autodistributive : ¬ Binary.LeftAutodistributive Odbas.UnitInterval.strongAnd :=
  Absorbing.not_leftAutodistributive strongAnd_monoid strongAnd_half

theorem right_autodistributive : ¬ Binary.RightAutodistributive Odbas.UnitInterval.strongAnd :=
  Absorbing.not_rightAutodistributive strongAnd_monoid strongAnd_half

theorem moufang : Binary.Moufang Odbas.UnitInterval.strongAnd :=
  Absorbing.moufang strongAnd_monoid

theorem left_alternative : Binary.LeftAlternative Odbas.UnitInterval.strongAnd :=
  Absorbing.leftAlternative strongAnd_monoid

theorem right_alternative : Binary.RightAlternative Odbas.UnitInterval.strongAnd :=
  Absorbing.rightAlternative strongAnd_monoid

theorem left_semimedial : Binary.LeftSemimedial Odbas.UnitInterval.strongAnd :=
  Absorbing.leftSemimedial strongAnd_monoid

theorem right_semimedial : Binary.RightSemimedial Odbas.UnitInterval.strongAnd :=
  Absorbing.rightSemimedial strongAnd_monoid

theorem medial : Binary.Medial Odbas.UnitInterval.strongAnd := Absorbing.medial strongAnd_monoid

theorem jordan_identity : Binary.JordanIdentity Odbas.UnitInterval.strongAnd :=
  Absorbing.jordanIdentity strongAnd_monoid

theorem central : ¬ Binary.Central Odbas.UnitInterval.strongAnd :=
  Absorbing.not_central strongAnd_monoid ne

theorem left_divisible : ¬ Binary.LeftDivisible Odbas.UnitInterval.strongAnd :=
  Absorbing.not_leftDivisible strongAnd_monoid ne

theorem right_divisible : ¬ Binary.RightDivisible Odbas.UnitInterval.strongAnd :=
  Absorbing.not_rightDivisible strongAnd_monoid ne

theorem torsion_free : Binary.TorsionFree Odbas.UnitInterval.strongAnd :=
  by
  have unit := unital
  obtain ⟨e, n, _⟩ := unit
  obtain rfl : e = ⟨1, by norm_num⟩ := Subtype.ext (by
    have h := congrArg Subtype.val (n ⟨1, by norm_num⟩).1
    change max ((1 : ℝ) + e.1 - 1) 0 = 1 at h
    rw [add_sub_cancel_left, max_eq_left e.2.1] at h; exact h)
  exact Repeats.conical n fun a b h => Subtype.ext (by
    have h : max (a.1 + b.1 - 1) 0 = 1 := congrArg Subtype.val h
    show b.1 = 1
    rcases max_cases (a.1 + b.1 - 1) 0 with k | k <;> linarith [k.1, a.2.2, b.2.2])

theorem radicable : Binary.Radicable Odbas.UnitInterval.strongAnd :=
  Radicable.strongAnd

theorem rigid : Binary.Rigid Odbas.UnitInterval.strongAnd :=
  Symmetries.unit_and

end binary.interval_01.and_luk
