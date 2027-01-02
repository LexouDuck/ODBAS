import Odbas
import Odbas.Reduce
import Proofs.binary.nat.max

/-! (ℕ, max) -/

namespace nary.nat.max
open Odbas

theorem closed : PartialNary.Closed (Odbas.Reduce.of Nat.max) :=
  Reduce.closed

theorem well_defined : PartialNary.WellDefined (Odbas.Reduce.of Nat.max) :=
  Reduce.wellDefined

theorem associative : PartialNary.Associative (Odbas.Reduce.of Nat.max) :=
  Reduce.associative binary.nat.max.associative

theorem commutative : PartialNary.Commutative (Odbas.Reduce.of Nat.max) :=
  Reduce.commutative binary.nat.max.associative binary.nat.max.commutative

theorem conservative : PartialNary.Conservative (Odbas.Reduce.of Nat.max) :=
  Reduce.conservative binary.nat.max.associative binary.nat.max.conservative

theorem cancellative : ¬ PartialNary.Cancellative (Odbas.Reduce.of Nat.max) :=
  Reduce.not_cancellative binary.nat.max.left_cancellative

theorem near_unanimity : ¬ PartialNary.NearUnanimity (Odbas.Reduce.of Nat.max) :=
  Reduce.not_nearUnanimity (a := 0) (b := 1) (by decide)

theorem malcev : ¬ PartialNary.Malcev (Odbas.Reduce.of Nat.max) :=
  Reduce.not_malcev (a := 1) (b := 0) (by decide)

theorem absorbant : ¬ PartialNary.Absorbant (Odbas.Reduce.of Nat.max) :=
  Reduce.not_absorbant (fun ⟨z, h⟩ => by have h := (h (z + 1)).1; have := Nat.le_max_left (z + 1) z; change Nat.max (z + 1) z = z at h; change z + 1 ≤ Nat.max (z + 1) z at this; omega)

theorem unital : PartialNary.Unital (Odbas.Reduce.of Nat.max) :=
  Reduce.unital binary.nat.max.associative binary.nat.max.unital

theorem conical : PartialNary.Conical (Odbas.Reduce.of Nat.max) :=
  Reduce.conical (e := 0) binary.nat.max.associative (fun a => ⟨Nat.max_zero a, Nat.zero_max a⟩) fun a b h => by change max a b = 0 at h; omega

theorem anticommutative : ¬ PartialNary.Anticommutative (Odbas.Reduce.of Nat.max) :=
  Reduce.not_anticommutative_of (a := 0) (b := 1) (by decide) (by decide) (by decide)

end nary.nat.max
