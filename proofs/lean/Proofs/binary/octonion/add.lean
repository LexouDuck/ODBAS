import Mathlib.Tactic.NormNum
import Odbas.Octonions
import Odbas.Radicable
import Odbas.Torsion

/-! (𝕆, +) -/

namespace binary.octonion.add
open Odbas

theorem closed : Binary.Closed ((· + ·) : Octonion → Octonion → Octonion) :=
  Generic.add_closed

theorem unital : Binary.Unital ((· + ·) : Octonion → Octonion → Octonion) :=
  Generic.add_unital

theorem inversible : Binary.Inversible ((· + ·) : Octonion → Octonion → Octonion) :=
  Generic.add_inversible

theorem left_cancellative :
    Binary.LeftCancellative ((· + ·) : Octonion → Octonion → Octonion) :=
  Generic.add_left_cancellative

theorem associative : Binary.Associative ((· + ·) : Octonion → Octonion → Octonion) :=
  Generic.add_associative

theorem commutative : Binary.Commutative ((· + ·) : Octonion → Octonion → Octonion) :=
  Generic.add_commutative

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· + ·) : Octonion → Octonion → Octonion) :=
  Generic.add_not_leftAbsorbant (x := 1) one_ne_zero

theorem idempotent : ¬ Binary.Idempotent ((· + ·) : Octonion → Octonion → Octonion) :=
  Generic.add_not_idempotent (x := 1) one_ne_zero

theorem unipotent : ¬ Binary.Unipotent ((· + ·) : Octonion → Octonion → Octonion) :=
  Generic.add_not_unipotent (x := 1) Hypercomplex.two_ne

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· + ·) : Octonion → Octonion → Octonion) :=
  Generic.add_not_leftZeropotent (x := 1) one_ne_zero

theorem well_defined : Binary.WellDefined ((· + ·) : Octonion → Octonion → Octonion) :=
  Generic.add_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· + ·) : Octonion → Octonion → Octonion) :=
  Generic.add_not_leftUnar (x := 1) one_ne_zero

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· + ·) : Octonion → Octonion → Octonion) :=
  Generic.add_not_leftAutodistributive (x := 1) one_ne_zero

theorem left_zero : ¬ Binary.LeftZero ((· + ·) : Octonion → Octonion → Octonion) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem right_zero : ¬ Binary.RightZero ((· + ·) : Octonion → Octonion → Octonion) :=
  fun h => absurd (h 1) (by norm_num)

theorem periodic : ¬ Binary.Periodic ((· + ·) : Octonion → Octonion → Octonion) :=
  Generic.add_not_periodic Hypercomplex.nsmul_ne

theorem central : ¬ Binary.Central ((· + ·) : Octonion → Octonion → Octonion) :=
  fun h => absurd (h 0 0 1) (by norm_num)

theorem moufang : Binary.Moufang ((· + ·) : Octonion → Octonion → Octonion) :=
  fun a b c => by show a + (b + (a + c)) = a + b + a + c; abel

theorem torsion_free :
    Binary.TorsionFree ((· + ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Torsion.module (G := Odbas.Octonion)

theorem radicable : Binary.Radicable ((· + ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) :=
  Radicable.module

end binary.octonion.add
