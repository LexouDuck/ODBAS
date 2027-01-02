import Mathlib.Tactic.NormNum
import Odbas.Octonions
import Odbas.Radicable
import Odbas.Torsion

/-! (𝕊, +) -/

namespace binary.sedenion.add
open Odbas

theorem closed : Binary.Closed ((· + ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.add_closed

theorem unital : Binary.Unital ((· + ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.add_unital

theorem inversible : Binary.Inversible ((· + ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.add_inversible

theorem left_cancellative :
    Binary.LeftCancellative ((· + ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.add_left_cancellative

theorem associative : Binary.Associative ((· + ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.add_associative

theorem commutative : Binary.Commutative ((· + ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.add_commutative

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· + ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.add_not_leftAbsorbant (x := 1) one_ne_zero

theorem idempotent : ¬ Binary.Idempotent ((· + ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.add_not_idempotent (x := 1) one_ne_zero

theorem unipotent : ¬ Binary.Unipotent ((· + ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.add_not_unipotent (x := 1) Hypercomplex.two_ne

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· + ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.add_not_leftZeropotent (x := 1) one_ne_zero

theorem well_defined :
    Binary.WellDefined ((· + ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.add_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· + ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.add_not_leftUnar (x := 1) one_ne_zero

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· + ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.add_not_leftAutodistributive (x := 1) one_ne_zero

theorem left_zero : ¬ Binary.LeftZero ((· + ·) : Sedenion → Sedenion → Sedenion) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem right_zero : ¬ Binary.RightZero ((· + ·) : Sedenion → Sedenion → Sedenion) :=
  fun h => absurd (h 1) (by norm_num)

theorem periodic : ¬ Binary.Periodic ((· + ·) : Sedenion → Sedenion → Sedenion) :=
  Generic.add_not_periodic Hypercomplex.nsmul_ne

theorem central : ¬ Binary.Central ((· + ·) : Sedenion → Sedenion → Sedenion) :=
  fun h => absurd (h 0 0 1) (by norm_num)

theorem moufang : Binary.Moufang ((· + ·) : Sedenion → Sedenion → Sedenion) :=
  fun a b c => by show a + (b + (a + c)) = a + b + a + c; abel

theorem torsion_free :
    Binary.TorsionFree ((· + ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Torsion.module (G := Odbas.Sedenion)

theorem radicable : Binary.Radicable ((· + ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) :=
  Radicable.module

end binary.sedenion.add
