import Mathlib.Data.Setoid.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Partitions
import Odbas.Symmetries

/-! (Part(X), ∨) -/

namespace binary.partition.join
open Odbas

theorem closed : ∀ (X : Type), Binary.Closed ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun _ => Bounded.closed Bounded.join

theorem well_defined :
    ∀ (X : Type), Binary.WellDefined ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun _ => Bounded.wellDefined Bounded.join

theorem associative :
    ∀ (X : Type), Binary.Associative ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun _ => Bounded.associative Bounded.join

theorem commutative :
    ∀ (X : Type), Binary.Commutative ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun _ => Bounded.commutative Bounded.join

theorem idempotent : ∀ (X : Type), Binary.Idempotent ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun _ => Bounded.idempotent Bounded.join

theorem unital : ∀ (X : Type), Binary.Unital ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun _ => Bounded.unital Bounded.join

theorem absorbant : ∀ (X : Type), Binary.Absorbant ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun _ => Bounded.absorbant Bounded.join

theorem medial : ∀ (X : Type), Binary.Medial ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun _ => Bounded.medial Bounded.join

theorem left_autodistributive :
    ∀ (X : Type), Binary.LeftAutodistributive ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun _ => Bounded.leftAutodistributive Bounded.join

theorem uniquely_regular :
    ∀ (X : Type), Binary.UniquelyRegular ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun _ => Bounded.uniquelyRegular Bounded.join

theorem weakly_inversible :
    ¬ ∀ (X : Type), Binary.WeaklyInversible ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_weaklyInversible Bounded.join Partitions.bool_ne.symm (h Bool)

theorem left_inversible :
    ¬ ∀ (X : Type), Binary.LeftInversible ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_leftInversible Bounded.join Partitions.bool_ne.symm (h Bool)

theorem right_inversible :
    ¬ ∀ (X : Type), Binary.RightInversible ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_rightInversible Bounded.join Partitions.bool_ne.symm (h Bool)

theorem left_cancellative :
    ¬ ∀ (X : Type), Binary.LeftCancellative ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_leftCancellative Bounded.join Partitions.bool_ne.symm (h Bool)

theorem right_cancellative :
    ¬ ∀ (X : Type), Binary.RightCancellative ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_rightCancellative Bounded.join Partitions.bool_ne.symm (h Bool)

theorem centerless :
    ¬ ∀ (X : Type), Binary.Centerless ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_centerless Bounded.join Partitions.bool_ne.symm (h Bool)

theorem anticommutative :
    ¬ ∀ (X : Type), Binary.Anticommutative ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_anticommutative Bounded.join Partitions.bool_ne.symm (h Bool)

theorem left_anticommutative :
    ¬ ∀ (X : Type), Binary.LeftAnticommutative ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_leftAnticommutative Bounded.join Partitions.bool_ne.symm (h Bool)

theorem right_anticommutative :
    ¬ ∀ (X : Type), Binary.RightAnticommutative ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_rightAnticommutative Bounded.join Partitions.bool_ne.symm (h Bool)

theorem unipotent : ¬ ∀ (X : Type), Binary.Unipotent ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_unipotent Bounded.join Partitions.bool_ne.symm (h Bool)

theorem periodic : ¬ ∀ (X : Type), Binary.Periodic ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_periodic Bounded.join Partitions.bool_ne.symm (h Bool)

theorem left_zeropotent :
    ¬ ∀ (X : Type), Binary.LeftZeropotent ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_leftZeropotent Bounded.join Partitions.bool_ne.symm (h Bool)

theorem right_zeropotent :
    ¬ ∀ (X : Type), Binary.RightZeropotent ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_rightZeropotent Bounded.join Partitions.bool_ne.symm (h Bool)

theorem left_unar : ¬ ∀ (X : Type), Binary.LeftUnar ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_leftUnar Bounded.join Partitions.bool_ne.symm (h Bool)

theorem right_unar : ¬ ∀ (X : Type), Binary.RightUnar ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_rightUnar Bounded.join Partitions.bool_ne.symm (h Bool)

theorem left_zero : ¬ ∀ (X : Type), Binary.LeftZero ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_leftZero Bounded.join Partitions.bool_ne.symm (h Bool)

theorem right_zero : ¬ ∀ (X : Type), Binary.RightZero ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_rightZero Bounded.join Partitions.bool_ne.symm (h Bool)

theorem central : ¬ ∀ (X : Type), Binary.Central ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_central Bounded.join Partitions.bool_ne.symm (h Bool)

theorem left_divisible :
    ¬ ∀ (X : Type), Binary.LeftDivisible ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_leftDivisible Bounded.join Partitions.bool_ne.symm (h Bool)

theorem right_divisible :
    ¬ ∀ (X : Type), Binary.RightDivisible ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Bounded.not_rightDivisible Bounded.join Partitions.bool_ne.symm (h Bool)

theorem conservative :
    ¬ ∀ (X : Type), Binary.Conservative ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => (h _ Partitions.a Partitions.b).elim
    (fun k => Partitions.a_top (k.symm.trans Partitions.join_ab))
    fun k => Partitions.b_top (k.symm.trans Partitions.join_ab)

private theorem back (s : Setoid (Fin 3)) : (s.comap (Equiv.swap 0 1)).comap (Equiv.swap 0 1) = s := by
  ext a b; show s.r _ _ ↔ s.r _ _; rw [Equiv.swap_apply_self, Equiv.swap_apply_self]
private theorem up {s t : Setoid (Fin 3)} (h : s ≤ t) : s.comap (Equiv.swap 0 1) ≤ t.comap (Equiv.swap 0 1) := fun _ _ k => h k
private theorem moves : (Setoid.ker fun x : Fin 3 => x = 0).comap (Equiv.swap 0 1) ≠ Setoid.ker fun x : Fin 3 => x = 0 := fun h => by
  have h : ((Equiv.swap (0 : Fin 3) 1 1 = 0) = (Equiv.swap (0 : Fin 3) 1 2 = 0)) ↔ (((1 : Fin 3) = 0) = ((2 : Fin 3) = 0)) := Setoid.ext_iff.mp h 1 2
  revert h; decide

theorem rigid : ¬ ∀ (X : Type), Binary.Rigid ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) :=
  fun h => Symmetries.not_rigid (fun s : Setoid (Fin 3) => s.comap (Equiv.swap 0 1)) back (fun a b => le_antisymm
    ((up (sup_le ((back a).symm.le.trans (up le_sup_left)) ((back b).symm.le.trans (up le_sup_right)))).trans (back _).le) (sup_le (up le_sup_left) (up le_sup_right))) moves (h (Fin 3))

end binary.partition.join
