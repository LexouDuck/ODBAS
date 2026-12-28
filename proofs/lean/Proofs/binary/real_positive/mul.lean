import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (ℝ⁺*, ×) -/

namespace binary.real_positive.mul
open Odbas

private abbrev two : Additive {x : ℝ // 0 < x} := Additive.ofMul (⟨2, two_pos⟩)
private theorem two_ne : two ≠ 0 := fun h => by
  have : (2 : ℝ) = 1 := congrArg (fun x : {x : ℝ // 0 < x} => x.val) h
  norm_num at this
private theorem four_ne : two + two ≠ 0 := fun h => by
  have : (2 * 2 : ℝ) = 1 := congrArg (fun x : {x : ℝ // 0 < x} => x.val) h
  norm_num at this

theorem closed :
    Binary.Closed ((· * ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.add_closed (G := Additive {x : ℝ // 0 < x})

theorem unital :
    Binary.Unital ((· * ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.add_unital (G := Additive {x : ℝ // 0 < x})

theorem inversible :
    Binary.Inversible ((· * ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.add_inversible (G := Additive {x : ℝ // 0 < x})

theorem left_cancellative :
    Binary.LeftCancellative ((· * ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.add_left_cancellative (G := Additive {x : ℝ // 0 < x})

theorem associative :
    Binary.Associative ((· * ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.add_associative (G := Additive {x : ℝ // 0 < x})

theorem commutative :
    Binary.Commutative ((· * ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.add_commutative (G := Additive {x : ℝ // 0 < x})

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· * ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.add_not_leftAbsorbant (G := Additive {x : ℝ // 0 < x}) two_ne

theorem idempotent :
    ¬ Binary.Idempotent ((· * ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.add_not_idempotent (G := Additive {x : ℝ // 0 < x}) two_ne

theorem unipotent :
    ¬ Binary.Unipotent ((· * ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.add_not_unipotent (G := Additive {x : ℝ // 0 < x}) four_ne

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· * ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.add_not_leftZeropotent (G := Additive {x : ℝ // 0 < x}) two_ne

theorem well_defined :
    Binary.WellDefined ((· * ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.add_wellDefined (G := Additive {x : ℝ // 0 < x})

theorem left_unar :
    ¬ Binary.LeftUnar ((· * ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.add_not_leftUnar (G := Additive {x : ℝ // 0 < x}) two_ne

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· * ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.add_not_leftAutodistributive (G := Additive {x : ℝ // 0 < x}) two_ne

end binary.real_positive.mul
