import Odbas
import Odbas.Reduce
import Proofs.binary.trit.max

/-! (𝕋, max) -/

namespace nary.trit.max
open Odbas

theorem closed : PartialNary.Closed (Odbas.Reduce.of Odbas.Trit.max) :=
  Reduce.closed

theorem well_defined : PartialNary.WellDefined (Odbas.Reduce.of Odbas.Trit.max) :=
  Reduce.wellDefined

theorem associative : PartialNary.Associative (Odbas.Reduce.of Odbas.Trit.max) :=
  Reduce.associative binary.trit.max.associative

theorem commutative : PartialNary.Commutative (Odbas.Reduce.of Odbas.Trit.max) :=
  Reduce.commutative binary.trit.max.associative binary.trit.max.commutative

theorem conservative : PartialNary.Conservative (Odbas.Reduce.of Odbas.Trit.max) :=
  Reduce.conservative binary.trit.max.associative binary.trit.max.conservative

theorem cancellative : ¬ PartialNary.Cancellative (Odbas.Reduce.of Odbas.Trit.max) :=
  Reduce.not_cancellative binary.trit.max.left_cancellative

theorem near_unanimity : ¬ PartialNary.NearUnanimity (Odbas.Reduce.of Odbas.Trit.max) :=
  Reduce.not_nearUnanimity (a := .«0») (b := .«2») (by decide)

theorem malcev : ¬ PartialNary.Malcev (Odbas.Reduce.of Odbas.Trit.max) :=
  Reduce.not_malcev (a := .«2») (b := .«0») (by decide)

theorem absorbant : PartialNary.Absorbant (Odbas.Reduce.of Odbas.Trit.max) :=
  by
  obtain ⟨z, h⟩ := binary.trit.max.absorbant
  exact Reduce.absorbant binary.trit.max.associative h

theorem unital : PartialNary.Unital (Odbas.Reduce.of Odbas.Trit.max) :=
  Reduce.unital binary.trit.max.associative binary.trit.max.unital

theorem conical : PartialNary.Conical (Odbas.Reduce.of Odbas.Trit.max) :=
  Reduce.conical (e := .«0») binary.trit.max.associative (by decide) (by decide)

theorem anticommutative : ¬ PartialNary.Anticommutative (Odbas.Reduce.of Odbas.Trit.max) :=
  Reduce.not_anticommutative_of (a := .«0») (b := .«2») (by decide) (by decide) (by decide)

end nary.trit.max
