import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Strings
import Odbas.Symmetries

/-! (Σ_∞*, &) -/

namespace binary.string_inf.concat
open Odbas
variable (A : Type) [Infinite A]
set_option linter.unusedSectionVars false

theorem well_defined : Binary.WellDefined ((· ++ ·) : List A → List A → List A) :=
  Strings.wellDefined

theorem closed : Binary.Closed ((· ++ ·) : List A → List A → List A) := Strings.closed

theorem unital : Binary.Unital ((· ++ ·) : List A → List A → List A) := Strings.unital

theorem weakly_inversible :
    ¬ ∀ (A : Type) [Infinite A], Binary.WeaklyInversible ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_weaklyInversible 0 (h ℕ)

theorem regular :
    ¬ ∀ (A : Type) [Infinite A], Binary.Regular ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_regular 0 (h ℕ)

theorem left_cancellative : Binary.LeftCancellative ((· ++ ·) : List A → List A → List A) :=
  Strings.leftCancellative

theorem right_cancellative : Binary.RightCancellative ((· ++ ·) : List A → List A → List A) :=
  Strings.rightCancellative

theorem associative : Binary.Associative ((· ++ ·) : List A → List A → List A) :=
  Strings.associative

theorem commutative :
    ¬ ∀ (A : Type) [Infinite A], Binary.Commutative ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_commutative (x := 0) (y := 1) (by decide) (h ℕ)

theorem anticommutative :
    ¬ ∀ (A : Type) [Infinite A], Binary.Anticommutative ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_anticommutative 0 (h ℕ)

theorem left_anticommutative :
    ¬ ∀ (A : Type) [Infinite A], Binary.LeftAnticommutative ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_leftAnticommutative 0 (h ℕ)

theorem right_anticommutative :
    ¬ ∀ (A : Type) [Infinite A], Binary.RightAnticommutative ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_rightAnticommutative 0 (h ℕ)

theorem left_absorbant :
    ¬ ∀ (A : Type) [Infinite A], Binary.LeftAbsorbant ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_leftAbsorbant 0 (h ℕ)

theorem right_absorbant :
    ¬ ∀ (A : Type) [Infinite A], Binary.RightAbsorbant ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_rightAbsorbant 0 (h ℕ)

theorem idempotent :
    ¬ ∀ (A : Type) [Infinite A], Binary.Idempotent ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_idempotent 0 (h ℕ)

theorem conservative :
    ¬ ∀ (A : Type) [Infinite A], Binary.Conservative ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_conservative 0 (h ℕ)

theorem unipotent :
    ¬ ∀ (A : Type) [Infinite A], Binary.Unipotent ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_unipotent 0 (h ℕ)

theorem periodic :
    ¬ ∀ (A : Type) [Infinite A], Binary.Periodic ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_periodic 0 (h ℕ)

theorem left_zeropotent :
    ¬ ∀ (A : Type) [Infinite A], Binary.LeftZeropotent ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_leftZeropotent 0 (h ℕ)

theorem right_zeropotent :
    ¬ ∀ (A : Type) [Infinite A], Binary.RightZeropotent ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_rightZeropotent 0 (h ℕ)

theorem left_unar :
    ¬ ∀ (A : Type) [Infinite A], Binary.LeftUnar ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_leftUnar 0 (h ℕ)

theorem right_unar :
    ¬ ∀ (A : Type) [Infinite A], Binary.RightUnar ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_rightUnar 0 (h ℕ)

theorem left_zero :
    ¬ ∀ (A : Type) [Infinite A], Binary.LeftZero ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_leftZero 0 (h ℕ)

theorem right_zero :
    ¬ ∀ (A : Type) [Infinite A], Binary.RightZero ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_rightZero 0 (h ℕ)

theorem left_autodistributive :
    ¬ ∀ (A : Type) [Infinite A], Binary.LeftAutodistributive ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_leftAutodistributive 0 (h ℕ)

theorem right_autodistributive :
    ¬ ∀ (A : Type) [Infinite A], Binary.RightAutodistributive ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_rightAutodistributive 0 (h ℕ)

theorem left_semimedial :
    ¬ ∀ (A : Type) [Infinite A], Binary.LeftSemimedial ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_leftSemimedial (x := 0) (y := 1) (by decide) (h ℕ)

theorem right_semimedial :
    ¬ ∀ (A : Type) [Infinite A], Binary.RightSemimedial ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_rightSemimedial (x := 0) (y := 1) (by decide) (h ℕ)

theorem medial :
    ¬ ∀ (A : Type) [Infinite A], Binary.Medial ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_medial (x := 0) (y := 1) (by decide) (h ℕ)

theorem central :
    ¬ ∀ (A : Type) [Infinite A], Binary.Central ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_central 0 (h ℕ)

theorem left_divisible :
    ¬ ∀ (A : Type) [Infinite A], Binary.LeftDivisible ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_leftDivisible 0 (h ℕ)

theorem right_divisible :
    ¬ ∀ (A : Type) [Infinite A], Binary.RightDivisible ((· ++ ·) : List A → List A → List A) :=
  fun h => Strings.not_rightDivisible 0 (h ℕ)

theorem centerless : Binary.Centerless ((· ++ ·) : List A → List A → List A) :=
  Strings.centerless fun a => exists_ne a

theorem torsion_free :
    ∀ (A : Type) [Infinite A], Binary.TorsionFree ((· ++ ·) : List A → List A → List A) :=
  fun _ _ => Repeats.conical (e := []) (fun a => ⟨List.append_nil a, rfl⟩) fun _ _ h => (List.append_eq_nil_iff.mp h).2

theorem radicable :
    ∀ (A : Type) [Infinite A], ¬ Binary.Radicable ((· ++ ·) : List A → List A → List A) :=
  fun A _ => Radicable.not_square (a := [(Infinite.natEmbedding A 0)]) fun x h => by
    have h := congrArg List.length h
    have h : (x ++ x).length = 1 := h
    rw [List.length_append] at h; omega

theorem rigid : ¬ ∀ (A : Type) [Infinite A], Binary.Rigid ((· ++ ·) : List A → List A → List A) :=
  fun h => Symmetries.not_rigid (op := ((· ++ ·) : List ℕ → List ℕ → List ℕ)) (List.map (Equiv.swap 0 1)) (fun a => by
    rw [List.map_map, show (Equiv.swap 0 1 ∘ Equiv.swap 0 1 : ℕ → ℕ) = id from funext (Equiv.symm_apply_apply (Equiv.swap 0 1)), List.map_id]) (fun _ _ => List.map_append) (a := [0]) (by decide) (h ℕ)

end binary.string_inf.concat
