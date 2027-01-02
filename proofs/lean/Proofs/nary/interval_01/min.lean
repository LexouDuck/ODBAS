import Odbas
import Odbas.Reduce
import Proofs.binary.interval_01.min

/-! ([0;1], min) -/

namespace nary.interval_01.min
open Odbas

theorem closed :
    PartialNary.Closed (Odbas.Reduce.of (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  Reduce.closed

theorem well_defined :
    PartialNary.WellDefined (Odbas.Reduce.of (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  Reduce.wellDefined

theorem associative :
    PartialNary.Associative (Odbas.Reduce.of (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  Reduce.associative binary.interval_01.min.associative

theorem commutative :
    PartialNary.Commutative (Odbas.Reduce.of (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  Reduce.commutative binary.interval_01.min.associative binary.interval_01.min.commutative

theorem conservative :
    PartialNary.Conservative (Odbas.Reduce.of (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  Reduce.conservative binary.interval_01.min.associative binary.interval_01.min.conservative

theorem cancellative :
    ¬ PartialNary.Cancellative (Odbas.Reduce.of (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  Reduce.not_cancellative binary.interval_01.min.left_cancellative

theorem near_unanimity :
    ¬ PartialNary.NearUnanimity (Odbas.Reduce.of (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  Reduce.not_nearUnanimity (a := ⟨1, by norm_num⟩) (b := ⟨0, by norm_num⟩) (by rw [min_self, min_eq_right (Subtype.mk_le_mk.mpr zero_le_one : (⟨0, by norm_num⟩ : {x : ℝ // 0 ≤ x ∧ x ≤ 1}) ≤ ⟨1, by norm_num⟩)]; exact fun h => zero_ne_one (congrArg Subtype.val h))

theorem malcev :
    ¬ PartialNary.Malcev (Odbas.Reduce.of (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  Reduce.not_malcev (a := ⟨0, by norm_num⟩) (b := ⟨1, by norm_num⟩) (by rw [min_self, min_eq_left (Subtype.mk_le_mk.mpr zero_le_one : (⟨0, by norm_num⟩ : {x : ℝ // 0 ≤ x ∧ x ≤ 1}) ≤ ⟨1, by norm_num⟩)]; exact fun h => zero_ne_one (congrArg Subtype.val h))

theorem absorbant :
    PartialNary.Absorbant (Odbas.Reduce.of (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  by
  obtain ⟨z, h⟩ := binary.interval_01.min.absorbant
  exact Reduce.absorbant binary.interval_01.min.associative h

theorem unital :
    PartialNary.Unital (Odbas.Reduce.of (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  Reduce.unital binary.interval_01.min.associative binary.interval_01.min.unital

theorem conical :
    PartialNary.Conical (Odbas.Reduce.of (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  Reduce.conical (e := ⟨1, by norm_num⟩) binary.interval_01.min.associative (fun a => ⟨min_eq_left a.2.2, min_eq_right a.2.2⟩) fun a b h =>
    ⟨le_antisymm a.2.2 (h.ge.trans (min_le_left a b)), le_antisymm b.2.2 (h.ge.trans (min_le_right a b))⟩

theorem anticommutative :
    ¬ PartialNary.Anticommutative (Odbas.Reduce.of (min : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1})) :=
  Reduce.not_anticommutative_of (a := ⟨0, by norm_num⟩) (b := ⟨1, by norm_num⟩) (min_self _) (min_self _) fun h => zero_ne_one (congrArg Subtype.val h)

end nary.interval_01.min
