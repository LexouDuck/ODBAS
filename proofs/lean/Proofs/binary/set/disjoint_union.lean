import Mathlib.Tactic.NormNum
import Odbas.LeftRegular
import Odbas.Radicable
import Odbas.SetOperations
import Odbas.Terms

/-! (Set, ⊔) -/

namespace binary.set.disjoint_union
open Odbas Odbas.Sets Odbas.Binary

theorem closed :
    Binary.Closed (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun _ _ => ⟨_, rfl⟩

theorem unital :
    ¬ Binary.Unital (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_unital

theorem left_unital :
    ¬ Binary.LeftUnital (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_leftUnital

theorem right_unital :
    ¬ Binary.RightUnital (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_rightUnital

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_weaklyInversible

theorem regular :
    ¬ Binary.Regular (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_regular

theorem uniquely_regular :
    ¬ Binary.UniquelyRegular (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_uniquelyRegular

theorem left_cancellative :
    Binary.LeftCancellative (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun _ _ _ h => (disjointUnion_inj h).2

theorem right_cancellative :
    Binary.RightCancellative (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun _ _ _ h => (disjointUnion_inj h).1

theorem associative :
    ¬ Binary.Associative (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_associative

theorem flexible :
    ¬ Binary.Flexible (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_flexible

theorem commutative :
    ¬ Binary.Commutative (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_commutative

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun ⟨z, h⟩ =>
  singleton_ne_empty ∅ (left_cancellative z _ _ ((h {∅}).trans (h ∅).symm))

theorem right_absorbant :
    ¬ Binary.RightAbsorbant (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun ⟨z, h⟩ =>
  singleton_ne_empty ∅ (right_cancellative z _ _ ((h {∅}).trans (h ∅).symm))

theorem idempotent :
    ¬ Binary.Idempotent (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_idempotent

theorem conservative :
    ¬ Binary.Conservative (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_conservative

theorem unipotent :
    ¬ Binary.Unipotent (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_unipotent

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_leftZeropotent

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_rightZeropotent

theorem well_defined :
    Binary.WellDefined (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  by
  rintro a b c d rfl rfl; rfl

theorem left_unar :
    ¬ Binary.LeftUnar (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_leftUnar

theorem right_unar :
    ¬ Binary.RightUnar (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_rightUnar

theorem left_zero :
    ¬ Binary.LeftZero (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_leftZero

theorem right_zero :
    ¬ Binary.RightZero (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_rightZero

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_leftAutodistributive

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_rightAutodistributive

theorem power_associative :
    ¬ Binary.PowerAssociative (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_powerAssociative

theorem moufang :
    ¬ Binary.Moufang (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_moufang

theorem left_alternative :
    ¬ Binary.LeftAlternative (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_leftAlternative

theorem right_alternative :
    ¬ Binary.RightAlternative (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_rightAlternative

theorem left_semimedial :
    ¬ Binary.LeftSemimedial (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_leftSemimedial

theorem right_semimedial :
    ¬ Binary.RightSemimedial (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_rightSemimedial

theorem medial :
    ¬ Binary.Medial (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_medial

theorem jordan_identity :
    ¬ Binary.JordanIdentity (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_jordanIdentity

theorem central :
    ¬ Binary.Central (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_central

theorem left_divisible :
    ¬ Binary.LeftDivisible (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_leftDivisible

theorem right_divisible :
    ¬ Binary.RightDivisible (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  disjointUnion_free.not_rightDivisible

theorem functionally_complete :
    ¬ Binary.FunctionallyComplete (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  Terms.not_complete_of (z := ∅) (b := {∅}) (by
      ext x; simp) fun h => by
    have : ∅ ∈ ({∅} : ZFSet.{0}) := ZFSet.mem_singleton.mpr rfl
    rw [h] at this; exact ZFSet.notMem_empty ∅ this

theorem left_regular :
    ¬ Binary.LeftRegular (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  -- ∅ is in the first set with the mark ∅, then the pair (∅, ∅) is
  have h := (ZFSet.ext_iff.mp (h {∅} ∅) (ZFSet.pair ∅ (ZFSet.pair ∅ ∅))).mp (by simp)
  simp only [ZFSet.mem_union, ZFSet.pair_mem_prod, ZFSet.mem_singleton, ZFSet.notMem_empty, and_false, or_false, true_and] at h
  have k : ({∅} : ZFSet.{0}) ∈ ZFSet.pair ∅ ∅ := by simp [ZFSet.pair]
  rw [h] at k; exact ZFSet.notMem_empty _ k

private theorem pair_ne {a b : ZFSet.{0}} : ZFSet.pair a b ≠ ∅ := fun h => by
  have : ({a} : ZFSet.{0}) ∈ ZFSet.pair a b := by simp [ZFSet.pair]
  rw [h] at this; exact ZFSet.notMem_empty _ this

theorem radicable :
    ¬ Binary.Radicable (fun a b => ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  Radicable.not_square (a := {∅}) fun x h => by
    have k := (ZFSet.ext_iff.mp h ∅).mpr (ZFSet.mem_singleton.mpr rfl)
    simp only [ZFSet.mem_union, ZFSet.mem_prod] at k
    rcases k with ⟨a, _, b, _, e⟩ | ⟨a, _, b, _, e⟩ <;> exact pair_ne e.symm

end binary.set.disjoint_union
