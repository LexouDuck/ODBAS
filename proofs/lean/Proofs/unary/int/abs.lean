import Odbas

/-! (ℤ, |…|) -/

namespace unary.int.abs
open Odbas Odbas.Unary

theorem closed : Closed (fun n : Int => (n.natAbs : Int)) := by intros; grind
theorem anti_identity : ¬ AntiIdentity (fun n : Int => (n.natAbs : Int)) :=
  fun h => absurd (h 0) (by decide)
theorem idempotent : Idempotent (fun n : Int => (n.natAbs : Int)) := by intros; grind
theorem unipotent : ¬ Unipotent (fun n : Int => (n.natAbs : Int)) :=
  fun h => absurd (h 0 1) (by decide)
theorem well_defined : WellDefined (fun n : Int => (n.natAbs : Int)) := by intros; grind
theorem decreasing : ¬ Decreasing (fun n : Int => (n.natAbs : Int)) :=
  fun h => absurd (h 0 1) (by decide)
theorem strictly_decreasing : ¬ StrictlyDecreasing (fun n : Int => (n.natAbs : Int)) :=
  fun h => absurd (h 0 1) (by decide)
theorem constant : ¬ Constant (fun n : Int => (n.natAbs : Int)) :=
  fun h => absurd (h 0 1) (by decide)

-- Not proved here, though the rules may settle it: has-fixed-point, identity, involutive, injective, surjective, increasing, strictly-increasing

end unary.int.abs
