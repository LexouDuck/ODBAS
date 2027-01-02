import Odbas
import Odbas.Reduce
import Proofs.binary.int.max

/-! (ℤ, max) -/

namespace nary.int.max
open Odbas

theorem closed : PartialNary.Closed (Odbas.Reduce.of (max : Int → Int → Int)) :=
  Reduce.closed

theorem well_defined : PartialNary.WellDefined (Odbas.Reduce.of (max : Int → Int → Int)) :=
  Reduce.wellDefined

theorem associative : PartialNary.Associative (Odbas.Reduce.of (max : Int → Int → Int)) :=
  Reduce.associative binary.int.max.associative

theorem commutative : PartialNary.Commutative (Odbas.Reduce.of (max : Int → Int → Int)) :=
  Reduce.commutative binary.int.max.associative binary.int.max.commutative

theorem conservative : PartialNary.Conservative (Odbas.Reduce.of (max : Int → Int → Int)) :=
  Reduce.conservative binary.int.max.associative binary.int.max.conservative

theorem cancellative : ¬ PartialNary.Cancellative (Odbas.Reduce.of (max : Int → Int → Int)) :=
  Reduce.not_cancellative binary.int.max.left_cancellative

theorem near_unanimity : ¬ PartialNary.NearUnanimity (Odbas.Reduce.of (max : Int → Int → Int)) :=
  Reduce.not_nearUnanimity (a := 0) (b := 1) (by decide)

theorem malcev : ¬ PartialNary.Malcev (Odbas.Reduce.of (max : Int → Int → Int)) :=
  Reduce.not_malcev (a := 1) (b := 0) (by decide)

theorem absorbant : ¬ PartialNary.Absorbant (Odbas.Reduce.of (max : Int → Int → Int)) :=
  Reduce.not_absorbant (fun ⟨z, h⟩ => by have h := (h (z + 1)).1; omega)

/-- There is always one that is less. -/
private theorem none : ¬ Binary.Unital (max : Int → Int → Int) :=
  fun ⟨e, h, _⟩ => by have h := (h (e - 1)).1; omega

theorem unital : ¬ PartialNary.Unital (Odbas.Reduce.of (max : Int → Int → Int)) :=
  Reduce.not_unital none

theorem conical : ¬ PartialNary.Conical (Odbas.Reduce.of (max : Int → Int → Int)) :=
  Reduce.not_conical none

theorem anticommutative : ¬ PartialNary.Anticommutative (Odbas.Reduce.of (max : Int → Int → Int)) :=
  Reduce.not_anticommutative none

end nary.int.max
