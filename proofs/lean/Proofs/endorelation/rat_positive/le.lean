import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Algebra.Order.Ring.Rat
import Odbas.Orders
import Odbas.Generic

/-! (ℚ⁺*, ≤) -/

namespace endorelation.rat_positive.le
open Odbas

theorem reflexive :
    Endorelation.Reflexive ((· ≤ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Orders.le_reflexive

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· ≤ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Orders.le_antiSymmetric

theorem transitive :
    Endorelation.Transitive ((· ≤ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Orders.le_transitive

theorem comparable :
    Endorelation.Comparable ((· ≤ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Orders.le_comparable

end endorelation.rat_positive.le
