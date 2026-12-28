import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Basic.Real.Basic
import Odbas.Orders
import Odbas.Generic

/-! (ℝ⁺*, ≤) -/

namespace endorelation.real_positive.le
open Odbas

theorem reflexive :
    Endorelation.Reflexive ((· ≤ ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → Prop) :=
  Orders.le_reflexive

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· ≤ ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → Prop) :=
  Orders.le_antiSymmetric

theorem transitive :
    Endorelation.Transitive ((· ≤ ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → Prop) :=
  Orders.le_transitive

theorem comparable :
    Endorelation.Comparable ((· ≤ ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → Prop) :=
  Orders.le_comparable

end endorelation.real_positive.le
