import Odbas.Partitions

/-! (Part(X), ∧) -/

namespace binary.partition.meet
open Odbas

theorem closed : ∀ (X : Type), Binary.Closed ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun _ => Bounded.closed Bounded.meet

theorem well_defined :
    ∀ (X : Type), Binary.WellDefined ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun _ => Bounded.wellDefined Bounded.meet

theorem associative :
    ∀ (X : Type), Binary.Associative ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun _ => Bounded.associative Bounded.meet

theorem commutative :
    ∀ (X : Type), Binary.Commutative ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun _ => Bounded.commutative Bounded.meet

theorem idempotent : ∀ (X : Type), Binary.Idempotent ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun _ => Bounded.idempotent Bounded.meet

theorem unital : ∀ (X : Type), Binary.Unital ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun _ => Bounded.unital Bounded.meet

theorem absorbant : ∀ (X : Type), Binary.Absorbant ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun _ => Bounded.absorbant Bounded.meet

theorem medial : ∀ (X : Type), Binary.Medial ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun _ => Bounded.medial Bounded.meet

theorem left_autodistributive :
    ∀ (X : Type), Binary.LeftAutodistributive ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun _ => Bounded.leftAutodistributive Bounded.meet

theorem uniquely_regular :
    ∀ (X : Type), Binary.UniquelyRegular ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun _ => Bounded.uniquelyRegular Bounded.meet

theorem weakly_inversible :
    ¬ ∀ (X : Type), Binary.WeaklyInversible ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_weaklyInversible Bounded.meet Partitions.bool_ne (h Bool)

theorem left_inversible :
    ¬ ∀ (X : Type), Binary.LeftInversible ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_leftInversible Bounded.meet Partitions.bool_ne (h Bool)

theorem right_inversible :
    ¬ ∀ (X : Type), Binary.RightInversible ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_rightInversible Bounded.meet Partitions.bool_ne (h Bool)

theorem left_cancellative :
    ¬ ∀ (X : Type), Binary.LeftCancellative ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_leftCancellative Bounded.meet Partitions.bool_ne (h Bool)

theorem right_cancellative :
    ¬ ∀ (X : Type), Binary.RightCancellative ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_rightCancellative Bounded.meet Partitions.bool_ne (h Bool)

theorem centerless :
    ¬ ∀ (X : Type), Binary.Centerless ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_centerless Bounded.meet Partitions.bool_ne (h Bool)

theorem anticommutative :
    ¬ ∀ (X : Type), Binary.Anticommutative ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_anticommutative Bounded.meet Partitions.bool_ne (h Bool)

theorem left_anticommutative :
    ¬ ∀ (X : Type), Binary.LeftAnticommutative ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_leftAnticommutative Bounded.meet Partitions.bool_ne (h Bool)

theorem right_anticommutative :
    ¬ ∀ (X : Type), Binary.RightAnticommutative ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_rightAnticommutative Bounded.meet Partitions.bool_ne (h Bool)

theorem unipotent : ¬ ∀ (X : Type), Binary.Unipotent ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_unipotent Bounded.meet Partitions.bool_ne (h Bool)

theorem periodic : ¬ ∀ (X : Type), Binary.Periodic ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_periodic Bounded.meet Partitions.bool_ne (h Bool)

theorem left_zeropotent :
    ¬ ∀ (X : Type), Binary.LeftZeropotent ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_leftZeropotent Bounded.meet Partitions.bool_ne (h Bool)

theorem right_zeropotent :
    ¬ ∀ (X : Type), Binary.RightZeropotent ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_rightZeropotent Bounded.meet Partitions.bool_ne (h Bool)

theorem left_unar : ¬ ∀ (X : Type), Binary.LeftUnar ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_leftUnar Bounded.meet Partitions.bool_ne (h Bool)

theorem right_unar : ¬ ∀ (X : Type), Binary.RightUnar ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_rightUnar Bounded.meet Partitions.bool_ne (h Bool)

theorem left_zero : ¬ ∀ (X : Type), Binary.LeftZero ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_leftZero Bounded.meet Partitions.bool_ne (h Bool)

theorem right_zero : ¬ ∀ (X : Type), Binary.RightZero ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_rightZero Bounded.meet Partitions.bool_ne (h Bool)

theorem central : ¬ ∀ (X : Type), Binary.Central ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_central Bounded.meet Partitions.bool_ne (h Bool)

theorem left_divisible :
    ¬ ∀ (X : Type), Binary.LeftDivisible ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_leftDivisible Bounded.meet Partitions.bool_ne (h Bool)

theorem right_divisible :
    ¬ ∀ (X : Type), Binary.RightDivisible ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_rightDivisible Bounded.meet Partitions.bool_ne (h Bool)

theorem conservative :
    ¬ ∀ (X : Type), Binary.Conservative ((· ⊓ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => (h _ Partitions.a Partitions.b).elim
    (fun k => Partitions.a_bot (k.symm.trans Partitions.meet_ab))
    fun k => Partitions.b_bot (k.symm.trans Partitions.meet_ab)

end binary.partition.meet
