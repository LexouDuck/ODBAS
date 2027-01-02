import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Odbas.Generic
import Odbas.Radicable
import Odbas.Torsion

/-! (ℚ⁺*, ×) -/

namespace binary.rat_positive.mul
open Odbas

private abbrev two : Additive {x : ℚ // 0 < x} := Additive.ofMul (⟨2, two_pos⟩)
private theorem two_ne : two ≠ 0 := fun h => by
  have : (2 : ℚ) = 1 := congrArg (fun x : {x : ℚ // 0 < x} => x.val) h
  norm_num at this
private theorem four_ne : two + two ≠ 0 := fun h => by
  have : (2 * 2 : ℚ) = 1 := congrArg (fun x : {x : ℚ // 0 < x} => x.val) h
  norm_num at this

theorem closed :
    Binary.Closed ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.add_closed (G := Additive {x : ℚ // 0 < x})

theorem unital :
    Binary.Unital ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.add_unital (G := Additive {x : ℚ // 0 < x})

theorem inversible :
    Binary.Inversible ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.add_inversible (G := Additive {x : ℚ // 0 < x})

theorem left_cancellative :
    Binary.LeftCancellative ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.add_left_cancellative (G := Additive {x : ℚ // 0 < x})

theorem associative :
    Binary.Associative ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.add_associative (G := Additive {x : ℚ // 0 < x})

theorem commutative :
    Binary.Commutative ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.add_commutative (G := Additive {x : ℚ // 0 < x})

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.add_not_leftAbsorbant (G := Additive {x : ℚ // 0 < x}) two_ne

theorem idempotent :
    ¬ Binary.Idempotent ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.add_not_idempotent (G := Additive {x : ℚ // 0 < x}) two_ne

theorem unipotent :
    ¬ Binary.Unipotent ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.add_not_unipotent (G := Additive {x : ℚ // 0 < x}) four_ne

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.add_not_leftZeropotent (G := Additive {x : ℚ // 0 < x}) two_ne

theorem well_defined :
    Binary.WellDefined ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.add_wellDefined (G := Additive {x : ℚ // 0 < x})

theorem left_unar :
    ¬ Binary.LeftUnar ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.add_not_leftUnar (G := Additive {x : ℚ // 0 < x}) two_ne

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.add_not_leftAutodistributive (G := Additive {x : ℚ // 0 < x}) two_ne

theorem periodic :
    ¬ Binary.Periodic ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.add_not_periodic (G := Additive {x : ℚ // 0 < x}) (x := two) fun n h => by
  have e : (2 : ℚ) ^ (n + 1) = 1 := congrArg (fun x : {x : ℚ // 0 < x} => (x : ℚ)) h
  have : (2 : ℕ) ^ (n + 1) = 1 := by exact_mod_cast e
  exact absurd this (Nat.one_lt_two_pow n.succ_ne_zero).ne'

theorem torsion_free :
    Binary.TorsionFree ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Torsion.mul fun n a h => Subtype.ext ((pow_eq_one_iff_of_nonneg a.2.le n.succ_ne_zero).mp (congrArg Subtype.val h))

theorem radicable :
    ¬ Binary.Radicable ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Radicable.not_square (a := ⟨2, by norm_num⟩) fun x h => Radicable.two_ne x.1 (congrArg Subtype.val h)

end binary.rat_positive.mul
