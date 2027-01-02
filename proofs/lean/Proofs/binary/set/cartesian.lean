import Mathlib.Tactic.NormNum
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.Radicable
import Odbas.SetOperations

/-! (Set, ×) -/

namespace binary.set.cartesian
open Odbas Odbas.Sets Odbas.Binary

theorem closed : Binary.Closed (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun _ _ => ⟨_, rfl⟩

theorem unital : ¬ Binary.Unital (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_unital

theorem left_unital : ¬ Binary.LeftUnital (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_leftUnital

theorem right_unital : ¬ Binary.RightUnital (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_rightUnital

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_weaklyInversible

theorem regular : ¬ Binary.Regular (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_regular

theorem uniquely_regular :
    ¬ Binary.UniquelyRegular (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_uniquelyRegular

theorem left_cancellative :
    ¬ Binary.LeftCancellative (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => singleton_ne_empty ∅ <| h ∅ _ _ <| ZFSet.ext fun x => by
  simp [ZFSet.mem_prod]

theorem left_cancellative_except :
    Binary.Except.LeftCancellative (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) ∅ :=
  prod_leftCancellative

theorem right_cancellative :
    ¬ Binary.RightCancellative (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => singleton_ne_empty ∅ <| h ∅ _ _ <| ZFSet.ext fun x => by
  simp [ZFSet.mem_prod]

theorem right_cancellative_except :
    Binary.Except.RightCancellative (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) ∅ :=
  prod_rightCancellative

theorem associative : ¬ Binary.Associative (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_associative

theorem flexible : ¬ Binary.Flexible (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_flexible

theorem commutative : ¬ Binary.Commutative (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_commutative

theorem absorbant : Binary.Absorbant (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  ⟨∅, fun a => by constructor <;> exact ZFSet.ext fun x => by simp [ZFSet.mem_prod]⟩

theorem idempotent : ¬ Binary.Idempotent (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_idempotent

theorem conservative : ¬ Binary.Conservative (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_conservative

theorem unipotent : ¬ Binary.Unipotent (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_unipotent

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_leftZeropotent

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_rightZeropotent

theorem well_defined : Binary.WellDefined (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := by
  rintro a b c d rfl rfl; rfl

theorem left_unar : ¬ Binary.LeftUnar (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_leftUnar

theorem right_unar : ¬ Binary.RightUnar (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_rightUnar

theorem left_zero : ¬ Binary.LeftZero (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_leftZero

theorem right_zero : ¬ Binary.RightZero (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_rightZero

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_leftAutodistributive

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_rightAutodistributive

theorem power_associative :
    ¬ Binary.PowerAssociative (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_powerAssociative

theorem moufang : ¬ Binary.Moufang (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_moufang

theorem left_alternative :
    ¬ Binary.LeftAlternative (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_leftAlternative

theorem right_alternative :
    ¬ Binary.RightAlternative (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_rightAlternative

theorem left_semimedial :
    ¬ Binary.LeftSemimedial (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_leftSemimedial

theorem right_semimedial :
    ¬ Binary.RightSemimedial (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_rightSemimedial

theorem medial : ¬ Binary.Medial (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_medial

theorem jordan_identity :
    ¬ Binary.JordanIdentity (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_jordanIdentity

theorem central : ¬ Binary.Central (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_central

theorem left_divisible :
    ¬ Binary.LeftDivisible (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_leftDivisible

theorem right_divisible :
    ¬ Binary.RightDivisible (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  prod_free.not_rightDivisible

theorem left_regular : ¬ Binary.LeftRegular (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  have h := (ZFSet.ext_iff.mp (h {∅} {∅}) (ZFSet.pair (ZFSet.pair ∅ ∅) ∅)).mp (by simp)
  simp only [ZFSet.pair_mem_prod, ZFSet.mem_singleton, and_true] at h
  have k : ({∅} : ZFSet.{0}) ∈ ZFSet.pair ∅ ∅ := by simp [ZFSet.pair]
  rw [h] at k; exact ZFSet.notMem_empty _ k

private theorem pair_ne {a b : ZFSet.{0}} : ZFSet.pair a b ≠ ∅ := fun h => by
  have : ({a} : ZFSet.{0}) ∈ ZFSet.pair a b := by simp [ZFSet.pair]
  rw [h] at this; exact ZFSet.notMem_empty _ this

theorem radicable : ¬ Binary.Radicable (ZFSet.prod : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  Radicable.not_square (a := {∅}) fun x h => by
    have k := (ZFSet.ext_iff.mp h ∅).mpr (ZFSet.mem_singleton.mpr rfl)
    obtain ⟨a, _, b, _, e⟩ := ZFSet.mem_prod.mp k
    exact pair_ne e.symm

end binary.set.cartesian
