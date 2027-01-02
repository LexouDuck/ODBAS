import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.NormNum
import Odbas.Groups
import Odbas.Radicable
import Odbas.Torsion
import Odbas.Towers

/-! (F₂, ·) -/

namespace binary.free_group.op
open Odbas

private abbrev a : FreeGroup Bool := .of true
private abbrev b : FreeGroup Bool := .of false
/-- How many times a letter is there, less those of its inverse. -/
private def count (x : Bool) : FreeGroup Bool →* Multiplicative ℤ :=
  FreeGroup.lift fun y => .ofAdd (if y = x then 1 else 0)
private theorem aa : a * a ≠ 1 := fun h => by
  have := congrArg (fun w => (count true w).toAdd) h; simp [count] at this
private theorem ab : a * b ≠ b * a := by decide

theorem closed : Binary.Closed ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.closed

theorem well_defined :
    Binary.WellDefined ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.wellDefined

theorem associative :
    Binary.Associative ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.associative

theorem unital : Binary.Unital ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.unital

theorem inversible :
    Binary.Inversible ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.inversible

theorem left_cancellative :
    Binary.LeftCancellative ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.leftCancellative

theorem right_cancellative :
    Binary.RightCancellative ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.rightCancellative

theorem uniquely_regular :
    Binary.UniquelyRegular ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.uniquelyRegular

theorem left_divisible :
    Binary.LeftDivisible ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.leftDivisible

theorem right_divisible :
    Binary.RightDivisible ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.rightDivisible

theorem anticommutative :
    ¬ Binary.Anticommutative ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.not_anticommutative aa

theorem left_anticommutative :
    ¬ Binary.LeftAnticommutative ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.not_leftAnticommutative aa

theorem right_anticommutative :
    ¬ Binary.RightAnticommutative ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.not_rightAnticommutative aa

theorem unipotent :
    ¬ Binary.Unipotent ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.not_unipotent aa

theorem idempotent :
    ¬ Binary.Idempotent ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.not_idempotent aa

theorem conservative :
    ¬ Binary.Conservative ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.not_conservative aa

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.not_leftAbsorbant aa

theorem right_absorbant :
    ¬ Binary.RightAbsorbant ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.not_rightAbsorbant aa

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.not_leftZeropotent aa

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.not_rightZeropotent aa

theorem left_unar :
    ¬ Binary.LeftUnar ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.not_leftUnar aa

theorem right_unar :
    ¬ Binary.RightUnar ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.not_rightUnar aa

theorem left_zero :
    ¬ Binary.LeftZero ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.not_leftZero aa

theorem right_zero :
    ¬ Binary.RightZero ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.not_rightZero aa

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.not_leftAutodistributive aa

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.not_rightAutodistributive aa

theorem central : ¬ Binary.Central ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.not_central aa

theorem commutative :
    ¬ Binary.Commutative ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.not_commutative ab

theorem left_semimedial :
    ¬ Binary.LeftSemimedial ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.not_leftSemimedial ab

theorem right_semimedial :
    ¬ Binary.RightSemimedial ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.not_rightSemimedial ab

theorem medial : ¬ Binary.Medial ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Groups.not_medial ab

theorem periodic :
    ¬ Binary.Periodic ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  fun ⟨e, u, p⟩ => by
  obtain ⟨n, h⟩ := p a
  rw [Groups.only u, Groups.power_eq] at h
  have := congrArg (fun w => (count true w).toAdd) h
  simp [count] at this; omega

theorem centerless :
    Binary.Centerless ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  ⟨1, Groups.neutral, fun z c => by
  -- the first letter of z, if it has one, is not that of y z, for another letter y
  by_contra n
  have w : z.toWord ≠ [] := fun w => n (FreeGroup.toWord_eq_nil_iff.mp w)
  obtain ⟨⟨x, s⟩, t, e⟩ := List.exists_cons_of_ne_nil w
  have left : (FreeGroup.of (!x) * z).toWord = (!x, true) :: z.toWord := by
    rw [FreeGroup.toWord_mul, FreeGroup.toWord_of]
    refine FreeGroup.isReduced_iff_reduce_eq.mp ?_
    have r := FreeGroup.isReduced_toWord (x := z)
    rw [e] at r ⊢
    exact List.isChain_cons_cons.mpr ⟨fun k => absurd k (by simp), r⟩
  -- z y has as many letters as y z, so that none of them has gone away
  have right : (z * FreeGroup.of (!x)).toWord = z.toWord ++ [(!x, true)] := by
    have s := FreeGroup.toWord_mul_sublist z (FreeGroup.of (!x))
    rw [FreeGroup.toWord_of] at s
    refine s.eq_of_length ?_
    rw [← show FreeGroup.of (!x) * z = z * FreeGroup.of (!x) from (c _).symm, left]; simp
  have same : FreeGroup.of (!x) * z = z * FreeGroup.of (!x) := (c _).symm
  rw [same, right, e] at left
  have := (List.cons.inj left).1
  exact absurd (congrArg Prod.fst this) (by simp)⟩

theorem torsion_free :
    Binary.TorsionFree ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Torsion.free_group

theorem simple : ¬ Binary.Simple ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Towers.not_simple_hom (FreeGroup.lift fun _ : Bool => (Multiplicative.ofAdd (1 : ZMod 2)))
  (a := .of true * .of true) (b := .of true) (by simp; decide) (by decide) (by simp)

theorem solvable : ¬ Binary.Solvable ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Towers.not_solvable fun h => by
  -- it gives all the permutations of 5 elements, from two of them
  have s : Function.Surjective (FreeGroup.lift fun b : Bool => if b then finRotate 5 else Equiv.swap 0 1) := by
    rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, eq_top_iff]
    rw [← Equiv.Perm.closure_cycle_adjacent_swap (σ := finRotate 5) (isCycle_finRotate_of_le (by decide)) (support_finRotate_of_le (by decide)) 0]
    refine Subgroup.closure_mono ?_
    rintro _ (rfl | rfl)
    · exact ⟨true, rfl⟩
    · exact ⟨false, by decide⟩
  exact Towers.not_solvable_symmetric (solvable_of_surjective s)

theorem radicable : ¬ Binary.Radicable ((· * ·) : FreeGroup Bool → FreeGroup Bool → FreeGroup Bool) :=
  Radicable.not_square (a := .of true) fun x h => by
    have h := congrArg (FreeGroup.lift fun _ : Bool => Multiplicative.ofAdd (1 : ℤ)) h
    have h := congrArg Multiplicative.toAdd h
    rw [map_mul, FreeGroup.lift_apply_of, toAdd_mul, toAdd_ofAdd] at h
    omega

end binary.free_group.op
