import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.NearMisses
import Odbas.Radicable
import Odbas.RealSymmetries
import Odbas.Symmetries
import Odbas.UnitInterval

/-! ([0;1], ⊻_P) -/

namespace binary.interval_01.xor_prob
open Odbas Odbas.UnitInterval

theorem well_defined : Binary.WellDefined Odbas.UnitInterval.probXor :=
  Absorbing.wellDefined probXor_monoid

theorem closed : Binary.Closed Odbas.UnitInterval.probXor := Absorbing.closed probXor_monoid

theorem unital : Binary.Unital Odbas.UnitInterval.probXor := Absorbing.unital probXor_monoid

theorem left_unital : Binary.LeftUnital Odbas.UnitInterval.probXor :=
  Absorbing.leftUnital probXor_monoid

theorem right_unital : Binary.RightUnital Odbas.UnitInterval.probXor :=
  Absorbing.rightUnital probXor_monoid

theorem inversible : ¬ Binary.Inversible Odbas.UnitInterval.probXor :=
  Absorbing.not_inversible probXor_monoid half_ne_zero

theorem left_inversible : ¬ Binary.LeftInversible Odbas.UnitInterval.probXor :=
  Absorbing.not_leftInversible probXor_monoid half_ne_zero

theorem right_inversible : ¬ Binary.RightInversible Odbas.UnitInterval.probXor :=
  Absorbing.not_rightInversible probXor_monoid half_ne_zero

theorem weakly_inversible : ¬ Binary.WeaklyInversible Odbas.UnitInterval.probXor :=
  Absorbing.not_weaklyInversible probXor_monoid half_ne_zero

theorem regular : ¬ Binary.Regular Odbas.UnitInterval.probXor :=
  Absorbing.not_regular probXor_monoid probXor_never

theorem uniquely_regular : ¬ Binary.UniquelyRegular Odbas.UnitInterval.probXor :=
  Absorbing.not_uniquelyRegular probXor_monoid probXor_never

theorem left_cancellative : ¬ Binary.LeftCancellative Odbas.UnitInterval.probXor :=
  Absorbing.not_leftCancellative probXor_monoid half_ne_zero

theorem left_cancellative_except :
    Binary.Except.LeftCancellative Odbas.UnitInterval.probXor ⟨1 / 2, by norm_num⟩ :=
  fun _ _ _ h _ _ => probXor_cancel h

theorem right_cancellative : ¬ Binary.RightCancellative Odbas.UnitInterval.probXor :=
  Absorbing.not_rightCancellative probXor_monoid half_ne_zero

theorem right_cancellative_except :
    Binary.Except.RightCancellative Odbas.UnitInterval.probXor ⟨1 / 2, by norm_num⟩ :=
  fun a b c h _ _ k => probXor_cancel h <| by
  rw [probXor_monoid.commutative a, probXor_monoid.commutative a, k]

theorem associative : Binary.Associative Odbas.UnitInterval.probXor :=
  Absorbing.associative probXor_monoid

theorem flexible : Binary.Flexible Odbas.UnitInterval.probXor := Absorbing.flexible probXor_monoid

theorem commutative : Binary.Commutative Odbas.UnitInterval.probXor :=
  Absorbing.commutative probXor_monoid

theorem centerless : ¬ Binary.Centerless Odbas.UnitInterval.probXor :=
  Absorbing.not_centerless probXor_monoid half_ne_zero

theorem anticommutative : ¬ Binary.Anticommutative Odbas.UnitInterval.probXor :=
  Absorbing.not_anticommutative probXor_monoid half_ne_zero

theorem left_anticommutative : ¬ Binary.LeftAnticommutative Odbas.UnitInterval.probXor :=
  Absorbing.not_leftAnticommutative probXor_monoid half_ne_zero

theorem right_anticommutative : ¬ Binary.RightAnticommutative Odbas.UnitInterval.probXor :=
  Absorbing.not_rightAnticommutative probXor_monoid half_ne_zero

theorem absorbant : Binary.Absorbant Odbas.UnitInterval.probXor :=
  Absorbing.absorbant probXor_monoid

theorem left_absorbant : Binary.LeftAbsorbant Odbas.UnitInterval.probXor :=
  Absorbing.leftAbsorbant probXor_monoid

theorem right_absorbant : Binary.RightAbsorbant Odbas.UnitInterval.probXor :=
  Absorbing.rightAbsorbant probXor_monoid

theorem idempotent : ¬ Binary.Idempotent Odbas.UnitInterval.probXor :=
  Absorbing.not_idempotent probXor_monoid probXor_one

theorem conservative : ¬ Binary.Conservative Odbas.UnitInterval.probXor :=
  Absorbing.not_conservative probXor_monoid probXor_one

theorem unipotent : ¬ Binary.Unipotent Odbas.UnitInterval.probXor :=
  Absorbing.not_unipotent probXor_monoid half_ne_zero

theorem periodic : ¬ Binary.Periodic Odbas.UnitInterval.probXor :=
  Absorbing.not_periodic probXor_monoid half_ne_zero

theorem left_zeropotent : ¬ Binary.LeftZeropotent Odbas.UnitInterval.probXor :=
  Absorbing.not_leftZeropotent probXor_monoid half_ne_zero

theorem right_zeropotent : ¬ Binary.RightZeropotent Odbas.UnitInterval.probXor :=
  Absorbing.not_rightZeropotent probXor_monoid half_ne_zero

theorem left_unar : ¬ Binary.LeftUnar Odbas.UnitInterval.probXor :=
  Absorbing.not_leftUnar probXor_monoid half_ne_zero

theorem right_unar : ¬ Binary.RightUnar Odbas.UnitInterval.probXor :=
  Absorbing.not_rightUnar probXor_monoid half_ne_zero

theorem left_zero : ¬ Binary.LeftZero Odbas.UnitInterval.probXor :=
  Absorbing.not_leftZero probXor_monoid half_ne_zero

theorem right_zero : ¬ Binary.RightZero Odbas.UnitInterval.probXor :=
  Absorbing.not_rightZero probXor_monoid half_ne_zero

theorem left_autodistributive : ¬ Binary.LeftAutodistributive Odbas.UnitInterval.probXor :=
  Absorbing.not_leftAutodistributive probXor_monoid probXor_one

theorem right_autodistributive : ¬ Binary.RightAutodistributive Odbas.UnitInterval.probXor :=
  Absorbing.not_rightAutodistributive probXor_monoid probXor_one

theorem moufang : Binary.Moufang Odbas.UnitInterval.probXor := Absorbing.moufang probXor_monoid

theorem left_alternative : Binary.LeftAlternative Odbas.UnitInterval.probXor :=
  Absorbing.leftAlternative probXor_monoid

theorem right_alternative : Binary.RightAlternative Odbas.UnitInterval.probXor :=
  Absorbing.rightAlternative probXor_monoid

theorem left_semimedial : Binary.LeftSemimedial Odbas.UnitInterval.probXor :=
  Absorbing.leftSemimedial probXor_monoid

theorem right_semimedial : Binary.RightSemimedial Odbas.UnitInterval.probXor :=
  Absorbing.rightSemimedial probXor_monoid

theorem medial : Binary.Medial Odbas.UnitInterval.probXor := Absorbing.medial probXor_monoid

theorem jordan_identity : Binary.JordanIdentity Odbas.UnitInterval.probXor :=
  Absorbing.jordanIdentity probXor_monoid

theorem central : ¬ Binary.Central Odbas.UnitInterval.probXor :=
  Absorbing.not_central probXor_monoid half_ne_zero

theorem left_divisible : ¬ Binary.LeftDivisible Odbas.UnitInterval.probXor :=
  Absorbing.not_leftDivisible probXor_monoid half_ne_zero

theorem right_divisible : ¬ Binary.RightDivisible Odbas.UnitInterval.probXor :=
  Absorbing.not_rightDivisible probXor_monoid half_ne_zero

theorem torsion_free : ¬ Binary.TorsionFree Odbas.UnitInterval.probXor :=
  fun ⟨e, n, h⟩ => by
    -- 1 and 1 give 0
    have n := congrArg Subtype.val (n ⟨0, by norm_num⟩).1
    change (0 : ℝ) + e.1 - 2 * 0 * e.1 = 0 at n
    have h := congrArg Subtype.val (h ⟨1, by norm_num⟩ 1 (Subtype.ext (by show (1 : ℝ) + 1 - 2 * 1 * 1 = e.1; linarith)))
    change (1 : ℝ) = e.1 at h; linarith

theorem radicable : ¬ Binary.Radicable Odbas.UnitInterval.probXor :=
  Radicable.not_probXor

theorem rigid : ¬ Binary.Rigid Odbas.UnitInterval.probXor :=
  Symmetries.unit_probXor

end binary.interval_01.xor_prob
