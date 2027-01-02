import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Symmetries

/-! (ℚ⁺*, ÷) -/

namespace binary.rat_positive.div
open Odbas

private abbrev two : Additive {x : ℚ // 0 < x} := Additive.ofMul (⟨2, two_pos⟩)
private theorem two_ne : two ≠ 0 := fun h => by
  have : (2 : ℚ) = 1 := congrArg (fun x : {x : ℚ // 0 < x} => x.val) h
  norm_num at this
private theorem four_ne : two + two ≠ 0 := fun h => by
  have : (2 * 2 : ℚ) = 1 := congrArg (fun x : {x : ℚ // 0 < x} => x.val) h
  norm_num at this

theorem closed :
    Binary.Closed ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_closed (G := Additive {x : ℚ // 0 < x})

theorem left_unital :
    ¬ Binary.LeftUnital ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_not_leftUnital (G := Additive {x : ℚ // 0 < x}) four_ne

theorem right_unital :
    Binary.RightUnital ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_rightUnital (G := Additive {x : ℚ // 0 < x})

theorem weakly_inversible :
    Binary.WeaklyInversible ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_weaklyInversible (G := Additive {x : ℚ // 0 < x})

theorem associative :
    ¬ Binary.Associative ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_not_associative (G := Additive {x : ℚ // 0 < x}) four_ne

theorem flexible :
    ¬ Binary.Flexible ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_not_flexible (G := Additive {x : ℚ // 0 < x}) four_ne

theorem commutative :
    ¬ Binary.Commutative ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_not_commutative (G := Additive {x : ℚ // 0 < x}) four_ne

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_not_leftAbsorbant (G := Additive {x : ℚ // 0 < x}) two_ne

theorem right_absorbant :
    ¬ Binary.RightAbsorbant ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_not_rightAbsorbant (G := Additive {x : ℚ // 0 < x}) two_ne

theorem idempotent :
    ¬ Binary.Idempotent ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_not_idempotent (G := Additive {x : ℚ // 0 < x}) two_ne

theorem unipotent :
    Binary.Unipotent ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_unipotent (G := Additive {x : ℚ // 0 < x})

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_not_leftZeropotent (G := Additive {x : ℚ // 0 < x}) two_ne

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_not_rightZeropotent (G := Additive {x : ℚ // 0 < x}) two_ne

theorem well_defined :
    Binary.WellDefined ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_wellDefined (G := Additive {x : ℚ // 0 < x})

theorem left_unar :
    ¬ Binary.LeftUnar ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_not_leftUnar (G := Additive {x : ℚ // 0 < x}) two_ne

theorem right_unar :
    ¬ Binary.RightUnar ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_not_rightUnar (G := Additive {x : ℚ // 0 < x}) two_ne

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_not_leftAutodistributive (G := Additive {x : ℚ // 0 < x}) two_ne

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_not_rightAutodistributive (G := Additive {x : ℚ // 0 < x}) two_ne

theorem left_alternative :
    ¬ Binary.LeftAlternative ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_not_leftAlternative (G := Additive {x : ℚ // 0 < x}) four_ne

theorem right_alternative :
    ¬ Binary.RightAlternative ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_not_rightAlternative (G := Additive {x : ℚ // 0 < x}) four_ne

theorem medial :
    Binary.Medial ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_medial (G := Additive {x : ℚ // 0 < x})

theorem jordan_identity :
    Binary.JordanIdentity ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_jordanIdentity (G := Additive {x : ℚ // 0 < x})

theorem left_divisible :
    Binary.LeftDivisible ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_leftDivisible (G := Additive {x : ℚ // 0 < x})

theorem right_divisible :
    Binary.RightDivisible ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_rightDivisible (G := Additive {x : ℚ // 0 < x})

theorem uniquely_regular :
    Binary.UniquelyRegular ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_uniquelyRegular (G := Additive {x : ℚ // 0 < x})

theorem power_associative :
    ¬ Binary.PowerAssociative ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_not_powerAssociative (G := Additive {x : ℚ // 0 < x}) four_ne

theorem moufang :
    ¬ Binary.Moufang ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Generic.sub_not_moufang (G := Additive {x : ℚ // 0 < x}) four_ne

theorem left_involutory :
    Binary.LeftInvolutory ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  fun a b => div_div_cancel a b

theorem rigid : ¬ Binary.Rigid ((· / ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) :=
  Symmetries.not_rigid (·⁻¹) inv_inv (fun a b => by show (a / b)⁻¹ = a⁻¹ / b⁻¹; rw [inv_div_inv, inv_div]) (a := ⟨2, two_pos⟩) fun h => by
    have h := congrArg (fun x => x.val * 2) h
    norm_num at h

end binary.rat_positive.div
