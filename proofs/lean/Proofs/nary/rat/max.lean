import Mathlib.Tactic.Linarith
import Odbas
import Odbas.Reduce
import Proofs.binary.rat.max

/-! (ℚ, max) -/

namespace nary.rat.max
open Odbas

theorem closed : PartialNary.Closed (Odbas.Reduce.of (max : ℚ → ℚ → ℚ)) :=
  Reduce.closed

theorem well_defined : PartialNary.WellDefined (Odbas.Reduce.of (max : ℚ → ℚ → ℚ)) :=
  Reduce.wellDefined

theorem associative : PartialNary.Associative (Odbas.Reduce.of (max : ℚ → ℚ → ℚ)) :=
  Reduce.associative binary.rat.max.associative

theorem commutative : PartialNary.Commutative (Odbas.Reduce.of (max : ℚ → ℚ → ℚ)) :=
  Reduce.commutative binary.rat.max.associative binary.rat.max.commutative

theorem conservative : PartialNary.Conservative (Odbas.Reduce.of (max : ℚ → ℚ → ℚ)) :=
  Reduce.conservative binary.rat.max.associative binary.rat.max.conservative

theorem cancellative : ¬ PartialNary.Cancellative (Odbas.Reduce.of (max : ℚ → ℚ → ℚ)) :=
  Reduce.not_cancellative binary.rat.max.left_cancellative

theorem near_unanimity : ¬ PartialNary.NearUnanimity (Odbas.Reduce.of (max : ℚ → ℚ → ℚ)) :=
  Reduce.not_nearUnanimity (a := 0) (b := 1) (by norm_num)

theorem malcev : ¬ PartialNary.Malcev (Odbas.Reduce.of (max : ℚ → ℚ → ℚ)) :=
  Reduce.not_malcev (a := 1) (b := 0) (by norm_num)

theorem absorbant : ¬ PartialNary.Absorbant (Odbas.Reduce.of (max : ℚ → ℚ → ℚ)) :=
  Reduce.not_absorbant (fun ⟨z, h⟩ => by have h := (h (z + 1)).1; have := le_max_left (z + 1) z; linarith)

/-- There is always one that is less. -/
private theorem none : ¬ Binary.Unital (max : ℚ → ℚ → ℚ) :=
  fun ⟨e, h, _⟩ => by have h := (h (e - 1)).1; have := le_max_right (e - 1) e; linarith

theorem unital : ¬ PartialNary.Unital (Odbas.Reduce.of (max : ℚ → ℚ → ℚ)) :=
  Reduce.not_unital none

theorem conical : ¬ PartialNary.Conical (Odbas.Reduce.of (max : ℚ → ℚ → ℚ)) :=
  Reduce.not_conical none

theorem anticommutative : ¬ PartialNary.Anticommutative (Odbas.Reduce.of (max : ℚ → ℚ → ℚ)) :=
  Reduce.not_anticommutative none

end nary.rat.max
