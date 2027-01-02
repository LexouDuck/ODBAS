import Mathlib.Tactic.Linarith
import Odbas
import Odbas.Reduce
import Proofs.binary.real.min

/-! (ℝ, min) -/

namespace nary.real.min
open Odbas

theorem closed : PartialNary.Closed (Odbas.Reduce.of (min : ℝ → ℝ → ℝ)) :=
  Reduce.closed

theorem well_defined : PartialNary.WellDefined (Odbas.Reduce.of (min : ℝ → ℝ → ℝ)) :=
  Reduce.wellDefined

theorem associative : PartialNary.Associative (Odbas.Reduce.of (min : ℝ → ℝ → ℝ)) :=
  Reduce.associative binary.real.min.associative

theorem commutative : PartialNary.Commutative (Odbas.Reduce.of (min : ℝ → ℝ → ℝ)) :=
  Reduce.commutative binary.real.min.associative binary.real.min.commutative

theorem conservative : PartialNary.Conservative (Odbas.Reduce.of (min : ℝ → ℝ → ℝ)) :=
  Reduce.conservative binary.real.min.associative binary.real.min.conservative

theorem cancellative : ¬ PartialNary.Cancellative (Odbas.Reduce.of (min : ℝ → ℝ → ℝ)) :=
  Reduce.not_cancellative binary.real.min.left_cancellative

theorem near_unanimity : ¬ PartialNary.NearUnanimity (Odbas.Reduce.of (min : ℝ → ℝ → ℝ)) :=
  Reduce.not_nearUnanimity (a := 1) (b := 0) (by norm_num)

theorem malcev : ¬ PartialNary.Malcev (Odbas.Reduce.of (min : ℝ → ℝ → ℝ)) :=
  Reduce.not_malcev (a := 0) (b := 1) (by norm_num)

theorem absorbant : ¬ PartialNary.Absorbant (Odbas.Reduce.of (min : ℝ → ℝ → ℝ)) :=
  Reduce.not_absorbant (fun ⟨z, h⟩ => by have h := (h (z - 1)).1; have := min_le_left (z - 1) z; linarith)

/-- There is always one that is greater. -/
private theorem none : ¬ Binary.Unital (min : ℝ → ℝ → ℝ) :=
  fun ⟨e, h, _⟩ => by have h := (h (e + 1)).1; have := min_le_right (e + 1) e; linarith

theorem unital : ¬ PartialNary.Unital (Odbas.Reduce.of (min : ℝ → ℝ → ℝ)) :=
  Reduce.not_unital none

theorem conical : ¬ PartialNary.Conical (Odbas.Reduce.of (min : ℝ → ℝ → ℝ)) :=
  Reduce.not_conical none

theorem anticommutative : ¬ PartialNary.Anticommutative (Odbas.Reduce.of (min : ℝ → ℝ → ℝ)) :=
  Reduce.not_anticommutative none

end nary.real.min
