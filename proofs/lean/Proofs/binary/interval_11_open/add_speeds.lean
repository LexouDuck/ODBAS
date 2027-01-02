import Mathlib.Tactic.NormNum
import Odbas.OpenInterval
import Odbas.Radicable
import Odbas.Torsion

/-! (]-1;1[, ⊕_E) -/

namespace binary.interval_11_open.add_speeds
open Odbas Odbas.OpenInterval

theorem well_defined : Binary.WellDefined Odbas.OpenInterval.addSpeeds :=
  Generic.add_wellDefined (G := Speed)

theorem closed : Binary.Closed Odbas.OpenInterval.addSpeeds := Generic.add_closed (G := Speed)

theorem unital : Binary.Unital Odbas.OpenInterval.addSpeeds := Generic.add_unital (G := Speed)

theorem inversible : Binary.Inversible Odbas.OpenInterval.addSpeeds :=
  Generic.add_inversible (G := Speed)

theorem left_cancellative : Binary.LeftCancellative Odbas.OpenInterval.addSpeeds :=
  Generic.add_left_cancellative (G := Speed)

theorem associative : Binary.Associative Odbas.OpenInterval.addSpeeds :=
  Generic.add_associative (G := Speed)

theorem commutative : Binary.Commutative Odbas.OpenInterval.addSpeeds :=
  Generic.add_commutative (G := Speed)

theorem left_absorbant : ¬ Binary.LeftAbsorbant Odbas.OpenInterval.addSpeeds :=
  Generic.add_not_leftAbsorbant (G := Speed) fast_ne

theorem idempotent : ¬ Binary.Idempotent Odbas.OpenInterval.addSpeeds :=
  Generic.add_not_idempotent (G := Speed) fast_ne

theorem left_zeropotent : ¬ Binary.LeftZeropotent Odbas.OpenInterval.addSpeeds :=
  Generic.add_not_leftZeropotent (G := Speed) fast_ne

theorem left_unar : ¬ Binary.LeftUnar Odbas.OpenInterval.addSpeeds :=
  Generic.add_not_leftUnar (G := Speed) fast_ne

theorem left_autodistributive : ¬ Binary.LeftAutodistributive Odbas.OpenInterval.addSpeeds :=
  Generic.add_not_leftAutodistributive (G := Speed) fast_ne

theorem unipotent : ¬ Binary.Unipotent Odbas.OpenInterval.addSpeeds :=
  Generic.add_not_unipotent (G := Speed) fast_twice

theorem periodic : ¬ Binary.Periodic Odbas.OpenInterval.addSpeeds :=
  Generic.add_not_periodic (G := Speed) fast_never

theorem torsion_free : Binary.TorsionFree Odbas.OpenInterval.addSpeeds :=
  Torsion.speeds

theorem radicable : Binary.Radicable Odbas.OpenInterval.addSpeeds :=
  Radicable.open_speeds

end binary.interval_11_open.add_speeds
