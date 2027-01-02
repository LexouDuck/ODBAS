import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Symmetries

/-! (ℝ⁺*, ÷) -/

namespace binary.real_positive.div
open Odbas

private abbrev two : Additive {x : ℝ // 0 < x} := Additive.ofMul (⟨2, two_pos⟩)
private theorem two_ne : two ≠ 0 := fun h => by
  have : (2 : ℝ) = 1 := congrArg (fun x : {x : ℝ // 0 < x} => x.val) h
  norm_num at this
private theorem four_ne : two + two ≠ 0 := fun h => by
  have : (2 * 2 : ℝ) = 1 := congrArg (fun x : {x : ℝ // 0 < x} => x.val) h
  norm_num at this

theorem closed :
    Binary.Closed ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_closed (G := Additive {x : ℝ // 0 < x})

theorem left_unital :
    ¬ Binary.LeftUnital ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_not_leftUnital (G := Additive {x : ℝ // 0 < x}) four_ne

theorem right_unital :
    Binary.RightUnital ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_rightUnital (G := Additive {x : ℝ // 0 < x})

theorem weakly_inversible :
    Binary.WeaklyInversible ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_weaklyInversible (G := Additive {x : ℝ // 0 < x})

theorem associative :
    ¬ Binary.Associative ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_not_associative (G := Additive {x : ℝ // 0 < x}) four_ne

theorem flexible :
    ¬ Binary.Flexible ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_not_flexible (G := Additive {x : ℝ // 0 < x}) four_ne

theorem commutative :
    ¬ Binary.Commutative ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_not_commutative (G := Additive {x : ℝ // 0 < x}) four_ne

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_not_leftAbsorbant (G := Additive {x : ℝ // 0 < x}) two_ne

theorem right_absorbant :
    ¬ Binary.RightAbsorbant ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_not_rightAbsorbant (G := Additive {x : ℝ // 0 < x}) two_ne

theorem idempotent :
    ¬ Binary.Idempotent ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_not_idempotent (G := Additive {x : ℝ // 0 < x}) two_ne

theorem unipotent :
    Binary.Unipotent ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_unipotent (G := Additive {x : ℝ // 0 < x})

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_not_leftZeropotent (G := Additive {x : ℝ // 0 < x}) two_ne

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_not_rightZeropotent (G := Additive {x : ℝ // 0 < x}) two_ne

theorem well_defined :
    Binary.WellDefined ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_wellDefined (G := Additive {x : ℝ // 0 < x})

theorem left_unar :
    ¬ Binary.LeftUnar ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_not_leftUnar (G := Additive {x : ℝ // 0 < x}) two_ne

theorem right_unar :
    ¬ Binary.RightUnar ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_not_rightUnar (G := Additive {x : ℝ // 0 < x}) two_ne

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_not_leftAutodistributive (G := Additive {x : ℝ // 0 < x}) two_ne

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_not_rightAutodistributive (G := Additive {x : ℝ // 0 < x}) two_ne

theorem left_alternative :
    ¬ Binary.LeftAlternative ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_not_leftAlternative (G := Additive {x : ℝ // 0 < x}) four_ne

theorem right_alternative :
    ¬ Binary.RightAlternative ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_not_rightAlternative (G := Additive {x : ℝ // 0 < x}) four_ne

theorem medial :
    Binary.Medial ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_medial (G := Additive {x : ℝ // 0 < x})

theorem jordan_identity :
    Binary.JordanIdentity ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_jordanIdentity (G := Additive {x : ℝ // 0 < x})

theorem left_divisible :
    Binary.LeftDivisible ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_leftDivisible (G := Additive {x : ℝ // 0 < x})

theorem right_divisible :
    Binary.RightDivisible ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_rightDivisible (G := Additive {x : ℝ // 0 < x})

theorem uniquely_regular :
    Binary.UniquelyRegular ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_uniquelyRegular (G := Additive {x : ℝ // 0 < x})

theorem power_associative :
    ¬ Binary.PowerAssociative ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_not_powerAssociative (G := Additive {x : ℝ // 0 < x}) four_ne

theorem moufang :
    ¬ Binary.Moufang ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.sub_not_moufang (G := Additive {x : ℝ // 0 < x}) four_ne

theorem left_involutory :
    Binary.LeftInvolutory ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun a b => div_div_cancel a b

theorem rigid : ¬ Binary.Rigid ((· / ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Symmetries.not_rigid (·⁻¹) inv_inv (fun a b => by show (a / b)⁻¹ = a⁻¹ / b⁻¹; rw [inv_div_inv, inv_div]) (a := ⟨2, two_pos⟩) fun h => by
    have h := congrArg (fun x => x.val * 2) h
    norm_num at h

end binary.real_positive.div
