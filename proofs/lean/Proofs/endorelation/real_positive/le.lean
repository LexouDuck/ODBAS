import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Between
import Odbas.Complete
import Odbas.Generic
import Odbas.Moves
import Odbas.Orders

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

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· ≤ ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → Prop) :=
  Orders.le_not_hasIncreasingPair

theorem symmetric :
    ¬ Endorelation.Symmetric ((· ≤ ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → Prop) :=
  Orders.le_not_symmetric

theorem has_least :
    ¬ Endorelation.HasLeast ((· ≤ ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → Prop) :=
  Orders.le_not_hasLeast

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· ≤ ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → Prop) :=
  Orders.le_not_hasGreatest

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· ≤ ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → Prop) :=
  Orders.le_not_subsetsHaveLeast

theorem set_like : Endorelation.SetLike ((· ≤ ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite ((· ≤ ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → Prop) :=
  Between.not_part (K := ℝ) (p := fun x => 0 < x) (a := 1/4) (b := 1/2) (by norm_num) fun x _ _ => by linarith

theorem homogeneous :
    Endorelation.Homogeneous ((· ≤ ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → Prop) :=
  (Moves.even_positive (K := ℝ)).le

theorem dedekind_complete :
    Endorelation.DedekindComplete ((· ≤ ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → Prop) :=
  Complete.real_le fun _ _ _ ha _ h _ => ha.trans_le h

end endorelation.real_positive.le
