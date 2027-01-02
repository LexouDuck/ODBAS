import Odbas
import Odbas.Reduce
import Proofs.binary.interval_01.max

/-! ([0;1], max) -/

namespace nary.interval_01.max
open Odbas

theorem closed :
    PartialNary.Closed (Odbas.Reduce.of (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  Reduce.closed

theorem well_defined :
    PartialNary.WellDefined (Odbas.Reduce.of (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  Reduce.wellDefined

theorem associative :
    PartialNary.Associative (Odbas.Reduce.of (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  Reduce.associative binary.interval_01.max.associative

theorem commutative :
    PartialNary.Commutative (Odbas.Reduce.of (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  Reduce.commutative binary.interval_01.max.associative binary.interval_01.max.commutative

theorem conservative :
    PartialNary.Conservative (Odbas.Reduce.of (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  Reduce.conservative binary.interval_01.max.associative binary.interval_01.max.conservative

theorem cancellative :
    ¬ PartialNary.Cancellative (Odbas.Reduce.of (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  Reduce.not_cancellative binary.interval_01.max.left_cancellative

theorem near_unanimity :
    ¬ PartialNary.NearUnanimity (Odbas.Reduce.of (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  Reduce.not_nearUnanimity (a := ⟨0, by norm_num⟩) (b := ⟨1, by norm_num⟩) (by rw [max_self, max_eq_right (Subtype.mk_le_mk.mpr zero_le_one : (⟨0, by norm_num⟩ : {x : ℝ // 0 ≤ x ∧ x ≤ 1}) ≤ ⟨1, by norm_num⟩)]; exact fun h => one_ne_zero (congrArg Subtype.val h))

theorem malcev :
    ¬ PartialNary.Malcev (Odbas.Reduce.of (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  Reduce.not_malcev (a := ⟨1, by norm_num⟩) (b := ⟨0, by norm_num⟩) (by rw [max_self, max_eq_left (Subtype.mk_le_mk.mpr zero_le_one : (⟨0, by norm_num⟩ : {x : ℝ // 0 ≤ x ∧ x ≤ 1}) ≤ ⟨1, by norm_num⟩)]; exact fun h => one_ne_zero (congrArg Subtype.val h))

theorem absorbant :
    PartialNary.Absorbant (Odbas.Reduce.of (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  by
  obtain ⟨z, h⟩ := binary.interval_01.max.absorbant
  exact Reduce.absorbant binary.interval_01.max.associative h

theorem unital :
    PartialNary.Unital (Odbas.Reduce.of (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  Reduce.unital binary.interval_01.max.associative binary.interval_01.max.unital

theorem conical :
    PartialNary.Conical (Odbas.Reduce.of (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  Reduce.conical (e := ⟨0, by norm_num⟩) binary.interval_01.max.associative (fun a => ⟨max_eq_left a.2.1, max_eq_right a.2.1⟩) fun a b h =>
    ⟨le_antisymm ((le_max_left a b).trans h.le) a.2.1, le_antisymm ((le_max_right a b).trans h.le) b.2.1⟩

theorem anticommutative :
    ¬ PartialNary.Anticommutative (Odbas.Reduce.of (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  Reduce.not_anticommutative_of (a := ⟨0, by norm_num⟩) (b := ⟨1, by norm_num⟩) (max_self _) (max_self _) fun h => zero_ne_one (congrArg Subtype.val h)

end nary.interval_01.max
