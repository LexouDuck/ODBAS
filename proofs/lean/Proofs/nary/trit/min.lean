import Odbas
import Odbas.Reduce
import Proofs.binary.trit.min

/-! (𝕋, min) -/

namespace nary.trit.min
open Odbas

theorem closed : PartialNary.Closed (Odbas.Reduce.of Odbas.Trit.min) :=
  Reduce.closed

theorem well_defined : PartialNary.WellDefined (Odbas.Reduce.of Odbas.Trit.min) :=
  Reduce.wellDefined

theorem associative : PartialNary.Associative (Odbas.Reduce.of Odbas.Trit.min) :=
  Reduce.associative binary.trit.min.associative

theorem commutative : PartialNary.Commutative (Odbas.Reduce.of Odbas.Trit.min) :=
  Reduce.commutative binary.trit.min.associative binary.trit.min.commutative

theorem conservative : PartialNary.Conservative (Odbas.Reduce.of Odbas.Trit.min) :=
  Reduce.conservative binary.trit.min.associative binary.trit.min.conservative

theorem cancellative : ¬ PartialNary.Cancellative (Odbas.Reduce.of Odbas.Trit.min) :=
  Reduce.not_cancellative binary.trit.min.left_cancellative

theorem near_unanimity : ¬ PartialNary.NearUnanimity (Odbas.Reduce.of Odbas.Trit.min) :=
  Reduce.not_nearUnanimity (a := .«2») (b := .«0») (by decide)

theorem malcev : ¬ PartialNary.Malcev (Odbas.Reduce.of Odbas.Trit.min) :=
  Reduce.not_malcev (a := .«0») (b := .«2») (by decide)

theorem absorbant : PartialNary.Absorbant (Odbas.Reduce.of Odbas.Trit.min) :=
  by
  obtain ⟨z, h⟩ := binary.trit.min.absorbant
  exact Reduce.absorbant binary.trit.min.associative h

theorem unital : PartialNary.Unital (Odbas.Reduce.of Odbas.Trit.min) :=
  Reduce.unital binary.trit.min.associative binary.trit.min.unital

theorem conical : PartialNary.Conical (Odbas.Reduce.of Odbas.Trit.min) :=
  Reduce.conical (e := .«2») binary.trit.min.associative (by decide) (by decide)

theorem anticommutative : ¬ PartialNary.Anticommutative (Odbas.Reduce.of Odbas.Trit.min) :=
  Reduce.not_anticommutative_of (a := .«0») (b := .«2») (by decide) (by decide) (by decide)

end nary.trit.min
