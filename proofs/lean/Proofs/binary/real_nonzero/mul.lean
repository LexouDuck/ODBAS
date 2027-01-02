import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Generic
import Odbas.Radicable
import Odbas.Torsion

/-! (ℝ*, ×) -/

namespace binary.real_nonzero.mul
open Odbas

private noncomputable abbrev two : Additive ℝˣ := Additive.ofMul (Units.mk0 2 two_ne_zero)
private theorem two_ne : two ≠ 0 := fun h => by
  have : (2 : ℝ) = 1 := congrArg (fun x : ℝˣ => x.val) h
  norm_num at this
private theorem four_ne : two + two ≠ 0 := fun h => by
  have : (2 * 2 : ℝ) = 1 := congrArg (fun x : ℝˣ => x.val) h
  norm_num at this

theorem closed : Binary.Closed ((· * ·) : ℝˣ → ℝˣ → ℝˣ) := Generic.add_closed (G := Additive ℝˣ)

theorem unital : Binary.Unital ((· * ·) : ℝˣ → ℝˣ → ℝˣ) := Generic.add_unital (G := Additive ℝˣ)

theorem inversible : Binary.Inversible ((· * ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.add_inversible (G := Additive ℝˣ)

theorem left_cancellative : Binary.LeftCancellative ((· * ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.add_left_cancellative (G := Additive ℝˣ)

theorem associative : Binary.Associative ((· * ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.add_associative (G := Additive ℝˣ)

theorem commutative : Binary.Commutative ((· * ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.add_commutative (G := Additive ℝˣ)

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· * ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.add_not_leftAbsorbant (G := Additive ℝˣ) two_ne

theorem idempotent : ¬ Binary.Idempotent ((· * ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.add_not_idempotent (G := Additive ℝˣ) two_ne

theorem unipotent : ¬ Binary.Unipotent ((· * ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.add_not_unipotent (G := Additive ℝˣ) four_ne

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· * ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.add_not_leftZeropotent (G := Additive ℝˣ) two_ne

theorem well_defined : Binary.WellDefined ((· * ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.add_wellDefined (G := Additive ℝˣ)

theorem left_unar : ¬ Binary.LeftUnar ((· * ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.add_not_leftUnar (G := Additive ℝˣ) two_ne

theorem left_autodistributive : ¬ Binary.LeftAutodistributive ((· * ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.add_not_leftAutodistributive (G := Additive ℝˣ) two_ne

theorem periodic : ¬ Binary.Periodic ((· * ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.add_not_periodic (G := Additive ℝˣ) (x := two) fun n h => by
  have e : (2 : ℝ) ^ (n + 1) = 1 := congrArg (fun x : ℝˣ => (x : ℝ)) h
  have : (2 : ℕ) ^ (n + 1) = 1 := by exact_mod_cast e
  exact absurd this (Nat.one_lt_two_pow n.succ_ne_zero).ne'

theorem torsion_free : ¬ Binary.TorsionFree ((· * ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Torsion.minus (R := ℝˣ) fun h => by have h := congrArg Units.val h; norm_num at h

theorem radicable : ¬ Binary.Radicable ((· * ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Radicable.not_square (a := -1) fun x h => by
    have h : x.1 * x.1 = -1 := congrArg Units.val h
    nlinarith [mul_self_nonneg x.1]

end binary.real_nonzero.mul
