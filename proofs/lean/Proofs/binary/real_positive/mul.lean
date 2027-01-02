import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Radicable
import Odbas.Torsion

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

theorem periodic :
    ¬ Binary.Periodic ((· * ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Generic.add_not_periodic (G := Additive {x : ℝ // 0 < x}) (x := two) fun n h => by
  have e : (2 : ℝ) ^ (n + 1) = 1 := congrArg (fun x : {x : ℝ // 0 < x} => (x : ℝ)) h
  have : (2 : ℕ) ^ (n + 1) = 1 := by exact_mod_cast e
  exact absurd this (Nat.one_lt_two_pow n.succ_ne_zero).ne'

theorem torsion_free :
    Binary.TorsionFree ((· * ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Torsion.mul fun n a h => Subtype.ext ((pow_eq_one_iff_of_nonneg a.2.le n.succ_ne_zero).mp (congrArg Subtype.val h))

theorem radicable :
    Binary.Radicable ((· * ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Radicable.of_path (fun a n k => ⟨(a.1 ^ ((n + 1 : ℕ) : ℝ)⁻¹) ^ (k + 1), pow_pos (Real.rpow_pos_of_pos a.2 _) _⟩)
    (fun a n => Subtype.ext (Real.rpow_inv_natCast_pow a.2.le n.succ_ne_zero))
    (fun a n k _ => Subtype.ext (by
      show (a.1 ^ ((n + 1 : ℕ) : ℝ)⁻¹) ^ (k + 1) * (a.1 ^ ((n + 1 : ℕ) : ℝ)⁻¹) ^ (0 + 1) = (a.1 ^ ((n + 1 : ℕ) : ℝ)⁻¹) ^ (k + 1 + 1)
      ring))

end binary.real_positive.mul
