import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Generic
import Odbas.Radicable
import Odbas.Torsion

/-! (ℚ*, ×) -/

namespace binary.rat_nonzero.mul
open Odbas

private abbrev two : Additive ℚˣ := Additive.ofMul (Units.mk0 2 two_ne_zero)
private theorem two_ne : two ≠ 0 := fun h => by
  have : (2 : ℚ) = 1 := congrArg (fun x : ℚˣ => x.val) h
  norm_num at this
private theorem four_ne : two + two ≠ 0 := fun h => by
  have : (2 * 2 : ℚ) = 1 := congrArg (fun x : ℚˣ => x.val) h
  norm_num at this

theorem closed : Binary.Closed ((· * ·) : ℚˣ → ℚˣ → ℚˣ) := Generic.add_closed (G := Additive ℚˣ)

theorem unital : Binary.Unital ((· * ·) : ℚˣ → ℚˣ → ℚˣ) := Generic.add_unital (G := Additive ℚˣ)

theorem inversible : Binary.Inversible ((· * ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.add_inversible (G := Additive ℚˣ)

theorem left_cancellative : Binary.LeftCancellative ((· * ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.add_left_cancellative (G := Additive ℚˣ)

theorem associative : Binary.Associative ((· * ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.add_associative (G := Additive ℚˣ)

theorem commutative : Binary.Commutative ((· * ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.add_commutative (G := Additive ℚˣ)

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· * ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.add_not_leftAbsorbant (G := Additive ℚˣ) two_ne

theorem idempotent : ¬ Binary.Idempotent ((· * ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.add_not_idempotent (G := Additive ℚˣ) two_ne

theorem unipotent : ¬ Binary.Unipotent ((· * ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.add_not_unipotent (G := Additive ℚˣ) four_ne

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· * ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.add_not_leftZeropotent (G := Additive ℚˣ) two_ne

theorem well_defined : Binary.WellDefined ((· * ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.add_wellDefined (G := Additive ℚˣ)

theorem left_unar : ¬ Binary.LeftUnar ((· * ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.add_not_leftUnar (G := Additive ℚˣ) two_ne

theorem left_autodistributive : ¬ Binary.LeftAutodistributive ((· * ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.add_not_leftAutodistributive (G := Additive ℚˣ) two_ne

theorem periodic : ¬ Binary.Periodic ((· * ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.add_not_periodic (G := Additive ℚˣ) (x := two) fun n h => by
  have e : (2 : ℚ) ^ (n + 1) = 1 := congrArg (fun x : ℚˣ => (x : ℚ)) h
  have : (2 : ℕ) ^ (n + 1) = 1 := by exact_mod_cast e
  exact absurd this (Nat.one_lt_two_pow n.succ_ne_zero).ne'

theorem torsion_free : ¬ Binary.TorsionFree ((· * ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Torsion.minus (R := ℚˣ) fun h => by have h := congrArg Units.val h; norm_num at h

theorem radicable : ¬ Binary.Radicable ((· * ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Radicable.not_square (a := -1) fun x h => by
    have h : x.1 * x.1 = -1 := congrArg Units.val h
    nlinarith [mul_self_nonneg x.1]

end binary.rat_nonzero.mul
