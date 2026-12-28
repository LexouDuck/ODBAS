import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (ℂ*, ×) -/

namespace binary.complex_nonzero.mul
open Odbas

private noncomputable abbrev two : Additive ℂˣ := Additive.ofMul (Units.mk0 2 two_ne_zero)
private theorem two_ne : two ≠ 0 := fun h => by
  have : (2 : ℂ) = 1 := congrArg (fun x : ℂˣ => x.val) h
  norm_num at this
private theorem four_ne : two + two ≠ 0 := fun h => by
  have : (2 * 2 : ℂ) = 1 := congrArg (fun x : ℂˣ => x.val) h
  norm_num at this

theorem closed : Binary.Closed ((· * ·) : ℂˣ → ℂˣ → ℂˣ) := Generic.add_closed (G := Additive ℂˣ)

theorem unital : Binary.Unital ((· * ·) : ℂˣ → ℂˣ → ℂˣ) := Generic.add_unital (G := Additive ℂˣ)

theorem inversible : Binary.Inversible ((· * ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.add_inversible (G := Additive ℂˣ)

theorem left_cancellative : Binary.LeftCancellative ((· * ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.add_left_cancellative (G := Additive ℂˣ)

theorem associative : Binary.Associative ((· * ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.add_associative (G := Additive ℂˣ)

theorem commutative : Binary.Commutative ((· * ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.add_commutative (G := Additive ℂˣ)

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· * ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.add_not_leftAbsorbant (G := Additive ℂˣ) two_ne

theorem idempotent : ¬ Binary.Idempotent ((· * ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.add_not_idempotent (G := Additive ℂˣ) two_ne

theorem unipotent : ¬ Binary.Unipotent ((· * ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.add_not_unipotent (G := Additive ℂˣ) four_ne

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· * ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.add_not_leftZeropotent (G := Additive ℂˣ) two_ne

theorem well_defined : Binary.WellDefined ((· * ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.add_wellDefined (G := Additive ℂˣ)

theorem left_unar : ¬ Binary.LeftUnar ((· * ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.add_not_leftUnar (G := Additive ℂˣ) two_ne

theorem left_autodistributive : ¬ Binary.LeftAutodistributive ((· * ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.add_not_leftAutodistributive (G := Additive ℂˣ) two_ne

end binary.complex_nonzero.mul
