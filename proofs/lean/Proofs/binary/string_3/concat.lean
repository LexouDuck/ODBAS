import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Strings
import Odbas.Symmetries

/-! (Σ₃*, &) -/

namespace binary.string_3.concat
open Odbas

theorem well_defined :
    Binary.WellDefined ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.wellDefined

theorem closed : Binary.Closed ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.closed

theorem unital : Binary.Unital ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.unital

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_weaklyInversible 0

theorem regular : ¬ Binary.Regular ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_regular 0

theorem left_cancellative :
    Binary.LeftCancellative ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.leftCancellative

theorem right_cancellative :
    Binary.RightCancellative ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.rightCancellative

theorem associative :
    Binary.Associative ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.associative

theorem commutative :
    ¬ Binary.Commutative ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_commutative (x := 0) (y := 1) (by decide)

theorem anticommutative :
    ¬ Binary.Anticommutative ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_anticommutative 0

theorem left_anticommutative :
    ¬ Binary.LeftAnticommutative ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_leftAnticommutative 0

theorem right_anticommutative :
    ¬ Binary.RightAnticommutative ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_rightAnticommutative 0

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_leftAbsorbant 0

theorem right_absorbant :
    ¬ Binary.RightAbsorbant ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_rightAbsorbant 0

theorem idempotent :
    ¬ Binary.Idempotent ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_idempotent 0

theorem conservative :
    ¬ Binary.Conservative ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_conservative 0

theorem unipotent : ¬ Binary.Unipotent ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_unipotent 0

theorem periodic : ¬ Binary.Periodic ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_periodic 0

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_leftZeropotent 0

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_rightZeropotent 0

theorem left_unar : ¬ Binary.LeftUnar ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_leftUnar 0

theorem right_unar : ¬ Binary.RightUnar ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_rightUnar 0

theorem left_zero : ¬ Binary.LeftZero ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_leftZero 0

theorem right_zero : ¬ Binary.RightZero ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_rightZero 0

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_leftAutodistributive 0

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_rightAutodistributive 0

theorem left_semimedial :
    ¬ Binary.LeftSemimedial ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_leftSemimedial (x := 0) (y := 1) (by decide)

theorem right_semimedial :
    ¬ Binary.RightSemimedial ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_rightSemimedial (x := 0) (y := 1) (by decide)

theorem medial : ¬ Binary.Medial ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_medial (x := 0) (y := 1) (by decide)

theorem central : ¬ Binary.Central ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_central 0

theorem left_divisible :
    ¬ Binary.LeftDivisible ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_leftDivisible 0

theorem right_divisible :
    ¬ Binary.RightDivisible ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.not_rightDivisible 0

theorem centerless : Binary.Centerless ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Strings.centerless (by decide)

theorem torsion_free : Binary.TorsionFree ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Repeats.conical (e := []) (fun a => ⟨List.append_nil a, rfl⟩) fun _ _ h => (List.append_eq_nil_iff.mp h).2

theorem radicable : ¬ Binary.Radicable ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Radicable.not_square (a := [0]) fun x h => by
    have h := congrArg List.length h
    have h : (x ++ x).length = 1 := h
    rw [List.length_append] at h; omega

theorem rigid : ¬ Binary.Rigid ((· ++ ·) : List (Fin 3) → List (Fin 3) → List (Fin 3)) :=
  Symmetries.not_rigid (List.map (Equiv.swap 0 1)) (fun a => by rw [List.map_map, show (Equiv.swap 0 1 ∘ Equiv.swap 0 1 : Fin 3 → Fin 3) = id by decide, List.map_id]) (fun _ _ => List.map_append) (a := [0]) (by decide)

end binary.string_3.concat
