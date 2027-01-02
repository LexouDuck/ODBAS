import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Odbas.Between
import Odbas.Complete
import Odbas.Generic
import Odbas.Moves
import Odbas.Orders

/-! (ℚ, ≤) -/

namespace endorelation.rat.le
open Odbas

theorem reflexive : Endorelation.Reflexive ((· ≤ ·) : ℚ → ℚ → Prop) := Orders.le_reflexive

theorem symmetric : ¬ Endorelation.Symmetric ((· ≤ ·) : ℚ → ℚ → Prop) := Orders.le_not_symmetric

theorem anti_symmetric : Endorelation.AntiSymmetric ((· ≤ ·) : ℚ → ℚ → Prop) :=
  Orders.le_antiSymmetric

theorem transitive : Endorelation.Transitive ((· ≤ ·) : ℚ → ℚ → Prop) := Orders.le_transitive

theorem comparable : Endorelation.Comparable ((· ≤ ·) : ℚ → ℚ → Prop) := Orders.le_comparable

theorem has_least : ¬ Endorelation.HasLeast ((· ≤ ·) : ℚ → ℚ → Prop) := Orders.le_not_hasLeast

theorem has_greatest : ¬ Endorelation.HasGreatest ((· ≤ ·) : ℚ → ℚ → Prop) :=
  Orders.le_not_hasGreatest

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast ((· ≤ ·) : ℚ → ℚ → Prop) :=
  Orders.le_not_subsetsHaveLeast

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· ≤ ·) : ℚ → ℚ → Prop) :=
  Orders.le_not_hasIncreasingPair

theorem set_like : Endorelation.SetLike ((· ≤ ·) : ℚ → ℚ → Prop) := Endorelation.setLike _

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ≤ ·) : ℚ → ℚ → Prop) :=
  Between.not_le (zero_lt_one : (0 : ℚ) < 1)

theorem homogeneous : Endorelation.Homogeneous ((· ≤ ·) : ℚ → ℚ → Prop) :=
  (Moves.even_group (S := ℚ)).le

theorem dedekind_complete : ¬ Endorelation.DedekindComplete ((· ≤ ·) : ℚ → ℚ → Prop) :=
  Complete.not_rat id (fun r _ => ⟨r, rfl⟩) fun _ _ => Iff.rfl

end endorelation.rat.le
