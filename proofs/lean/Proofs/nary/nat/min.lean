import Odbas
import Odbas.Reduce
import Proofs.binary.nat.min

/-! (ℕ, min) -/

namespace nary.nat.min
open Odbas

theorem closed : PartialNary.Closed (Odbas.Reduce.of Nat.min) :=
  Reduce.closed

theorem well_defined : PartialNary.WellDefined (Odbas.Reduce.of Nat.min) :=
  Reduce.wellDefined

theorem associative : PartialNary.Associative (Odbas.Reduce.of Nat.min) :=
  Reduce.associative binary.nat.min.associative

theorem commutative : PartialNary.Commutative (Odbas.Reduce.of Nat.min) :=
  Reduce.commutative binary.nat.min.associative binary.nat.min.commutative

theorem conservative : PartialNary.Conservative (Odbas.Reduce.of Nat.min) :=
  Reduce.conservative binary.nat.min.associative binary.nat.min.conservative

theorem cancellative : ¬ PartialNary.Cancellative (Odbas.Reduce.of Nat.min) :=
  Reduce.not_cancellative binary.nat.min.left_cancellative

theorem near_unanimity : ¬ PartialNary.NearUnanimity (Odbas.Reduce.of Nat.min) :=
  Reduce.not_nearUnanimity (a := 1) (b := 0) (by decide)

theorem malcev : ¬ PartialNary.Malcev (Odbas.Reduce.of Nat.min) :=
  Reduce.not_malcev (a := 0) (b := 1) (by decide)

theorem absorbant : PartialNary.Absorbant (Odbas.Reduce.of Nat.min) :=
  Reduce.absorbant (z := 0) binary.nat.min.associative fun a => ⟨Nat.min_zero a, Nat.zero_min a⟩

/-- There is always one that is greater. -/
private theorem none : ¬ Binary.Unital Nat.min :=
  fun ⟨e, h, _⟩ => by have h : min (e + 1) e = e + 1 := (h (e + 1)).1; omega

theorem unital : ¬ PartialNary.Unital (Odbas.Reduce.of Nat.min) :=
  Reduce.not_unital none

theorem conical : ¬ PartialNary.Conical (Odbas.Reduce.of Nat.min) :=
  Reduce.not_conical none

theorem anticommutative : ¬ PartialNary.Anticommutative (Odbas.Reduce.of Nat.min) :=
  Reduce.not_anticommutative none

end nary.nat.min
