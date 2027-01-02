import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Between
import Odbas.Complete
import Odbas.Generic
import Odbas.Moves
import Odbas.Orders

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

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· ≤ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Orders.le_not_hasIncreasingPair

theorem symmetric :
    ¬ Endorelation.Symmetric ((· ≤ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Orders.le_not_symmetric

theorem has_least :
    ¬ Endorelation.HasLeast ((· ≤ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Orders.le_not_hasLeast

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· ≤ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Orders.le_not_hasGreatest

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· ≤ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Orders.le_not_subsetsHaveLeast

theorem set_like : Endorelation.SetLike ((· ≤ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite ((· ≤ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Between.not_part (K := ℚ) (p := fun x => 0 < x) (a := 1/4) (b := 1/2) (by norm_num) fun x _ _ => by linarith

theorem homogeneous :
    Endorelation.Homogeneous ((· ≤ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  (Moves.even_positive (K := ℚ)).le

theorem dedekind_complete :
    ¬ Endorelation.DedekindComplete ((· ≤ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Complete.not_rat Subtype.val (fun r h => ⟨⟨r, h⟩, rfl⟩) fun _ _ => Iff.rfl

end endorelation.rat_positive.le
