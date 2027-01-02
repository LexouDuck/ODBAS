import Odbas
import Odbas.FiniteCofinite
import Odbas.FiniteCofiniteFacts
import Odbas.Terms

/-! (FC(ℕ), ∪) -/

namespace binary.finite_cofinite.union
open Odbas

theorem well_defined :
    Binary.WellDefined ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.wellDefined Bounded.join

theorem closed :
    Binary.Closed ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.closed Bounded.join

theorem unital :
    Binary.Unital ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.unital Bounded.join

theorem left_inversible :
    ¬ Binary.LeftInversible ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.not_leftInversible Bounded.join FiniteCofinite.ne'

theorem right_inversible :
    ¬ Binary.RightInversible ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.not_rightInversible Bounded.join FiniteCofinite.ne'

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.not_weaklyInversible Bounded.join FiniteCofinite.ne'

theorem uniquely_regular :
    Binary.UniquelyRegular ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.uniquelyRegular Bounded.join

theorem left_cancellative :
    ¬ Binary.LeftCancellative ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.not_leftCancellative Bounded.join FiniteCofinite.ne'

theorem right_cancellative :
    ¬ Binary.RightCancellative ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.not_rightCancellative Bounded.join FiniteCofinite.ne'

theorem associative :
    Binary.Associative ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.associative Bounded.join

theorem flexible :
    Binary.Flexible ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem commutative :
    Binary.Commutative ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.commutative Bounded.join

theorem centerless :
    ¬ Binary.Centerless ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.not_centerless Bounded.join FiniteCofinite.ne'

theorem anticommutative :
    ¬ Binary.Anticommutative ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.not_anticommutative Bounded.join FiniteCofinite.ne'

theorem left_anticommutative :
    ¬ Binary.LeftAnticommutative ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.not_leftAnticommutative Bounded.join FiniteCofinite.ne'

theorem right_anticommutative :
    ¬ Binary.RightAnticommutative ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.not_rightAnticommutative Bounded.join FiniteCofinite.ne'

theorem absorbant :
    Binary.Absorbant ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.absorbant Bounded.join

theorem idempotent :
    Binary.Idempotent ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.idempotent Bounded.join

theorem conservative :
    ¬ Binary.Conservative ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  fun h => (h (FiniteCofinite.single 0) (FiniteCofinite.single 1)).elim (fun e => FiniteCofinite.one_zero (sup_eq_left.mp e)) fun e => FiniteCofinite.zero_one (sup_eq_right.mp e)

theorem left_regular :
    Binary.LeftRegular ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem unipotent :
    ¬ Binary.Unipotent ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.not_unipotent Bounded.join FiniteCofinite.ne'

theorem periodic :
    ¬ Binary.Periodic ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.not_periodic Bounded.join FiniteCofinite.ne'

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.not_leftZeropotent Bounded.join FiniteCofinite.ne'

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.not_rightZeropotent Bounded.join FiniteCofinite.ne'

theorem left_unar :
    ¬ Binary.LeftUnar ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.not_leftUnar Bounded.join FiniteCofinite.ne'

theorem right_unar :
    ¬ Binary.RightUnar ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.not_rightUnar Bounded.join FiniteCofinite.ne'

theorem left_zero :
    ¬ Binary.LeftZero ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.not_leftZero Bounded.join FiniteCofinite.ne'

theorem right_zero :
    ¬ Binary.RightZero ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.not_rightZero Bounded.join FiniteCofinite.ne'

theorem left_autodistributive :
    Binary.LeftAutodistributive ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.leftAutodistributive Bounded.join

theorem right_autodistributive :
    Binary.RightAutodistributive ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem diassociative :
    Binary.Diassociative ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem moufang :
    Binary.Moufang ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem left_alternative :
    Binary.LeftAlternative ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem right_alternative :
    Binary.RightAlternative ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem left_semimedial :
    Binary.LeftSemimedial ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem right_semimedial :
    Binary.RightSemimedial ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem medial :
    Binary.Medial ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.medial Bounded.join

theorem jordan_identity :
    Binary.JordanIdentity ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem central :
    ¬ Binary.Central ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.not_central Bounded.join FiniteCofinite.ne'

theorem functionally_complete :
    ¬ Binary.FunctionallyComplete ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Terms.not_complete_of (z := ⊥) (b := ⊤) (by simp) FiniteCofinite.ne'

theorem rigid :
    ¬ Binary.Rigid ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Symmetries.not_rigid FiniteCofinite.moved FiniteCofinite.moved_moved (fun a b => FiniteCofinite.ext fun x => by first | exact Iff.rfl | (simp only [FiniteCofinite.mem_diff, FiniteCofinite.mem_symmDiff]; exact Iff.rfl)) FiniteCofinite.moved_single

theorem left_divisible :
    ¬ Binary.LeftDivisible ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.not_leftDivisible Bounded.join FiniteCofinite.ne'

theorem right_divisible :
    ¬ Binary.RightDivisible ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Bounded.not_rightDivisible Bounded.join FiniteCofinite.ne'

end binary.finite_cofinite.union
