import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas.Between
import Odbas.Complete
import Odbas.Generic
import Odbas.Moves
import Odbas.Orders

/-! (ℝ, ≤) -/

namespace endorelation.real.le
open Odbas

theorem reflexive : Endorelation.Reflexive ((· ≤ ·) : ℝ → ℝ → Prop) := Orders.le_reflexive

theorem symmetric : ¬ Endorelation.Symmetric ((· ≤ ·) : ℝ → ℝ → Prop) := Orders.le_not_symmetric

theorem anti_symmetric : Endorelation.AntiSymmetric ((· ≤ ·) : ℝ → ℝ → Prop) :=
  Orders.le_antiSymmetric

theorem transitive : Endorelation.Transitive ((· ≤ ·) : ℝ → ℝ → Prop) := Orders.le_transitive

theorem comparable : Endorelation.Comparable ((· ≤ ·) : ℝ → ℝ → Prop) := Orders.le_comparable

theorem has_least : ¬ Endorelation.HasLeast ((· ≤ ·) : ℝ → ℝ → Prop) := Orders.le_not_hasLeast

theorem has_greatest : ¬ Endorelation.HasGreatest ((· ≤ ·) : ℝ → ℝ → Prop) :=
  Orders.le_not_hasGreatest

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast ((· ≤ ·) : ℝ → ℝ → Prop) :=
  Orders.le_not_subsetsHaveLeast

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· ≤ ·) : ℝ → ℝ → Prop) :=
  Orders.le_not_hasIncreasingPair

theorem set_like : Endorelation.SetLike ((· ≤ ·) : ℝ → ℝ → Prop) := Endorelation.setLike _

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ≤ ·) : ℝ → ℝ → Prop) :=
  Between.not_le (zero_lt_one : (0 : ℝ) < 1)

theorem homogeneous : Endorelation.Homogeneous ((· ≤ ·) : ℝ → ℝ → Prop) :=
  (Moves.even_group (S := ℝ)).le

theorem dedekind_complete : Endorelation.DedekindComplete ((· ≤ ·) : ℝ → ℝ → Prop) :=
  Complete.le

end endorelation.real.le
