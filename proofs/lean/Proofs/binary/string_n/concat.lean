import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Strings
import Odbas.Symmetries

/-! (Σₙ*, &) -/

namespace binary.string_n.concat
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

theorem well_defined :
    Binary.WellDefined ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  Strings.wellDefined

theorem closed : Binary.Closed ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  Strings.closed

theorem unital : Binary.Unital ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  Strings.unital

theorem weakly_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.WeaklyInversible ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_weaklyInversible 0 (h 2)

theorem regular :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Regular ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_regular 0 (h 2)

theorem left_cancellative :
    Binary.LeftCancellative ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  Strings.leftCancellative

theorem right_cancellative :
    Binary.RightCancellative ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  Strings.rightCancellative

theorem associative :
    Binary.Associative ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  Strings.associative

theorem commutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Commutative ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_commutative (x := 0) (y := 1) (by decide) (h 2)

theorem anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Anticommutative ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_anticommutative 0 (h 2)

theorem left_anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAnticommutative ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_leftAnticommutative 0 (h 2)

theorem right_anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAnticommutative ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_rightAnticommutative 0 (h 2)

theorem left_absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAbsorbant ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_leftAbsorbant 0 (h 2)

theorem right_absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAbsorbant ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_rightAbsorbant 0 (h 2)

theorem idempotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Idempotent ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_idempotent 0 (h 2)

theorem conservative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Conservative ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_conservative 0 (h 2)

theorem unipotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Unipotent ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_unipotent 0 (h 2)

theorem periodic :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Periodic ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_periodic 0 (h 2)

theorem left_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftZeropotent ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_leftZeropotent 0 (h 2)

theorem right_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightZeropotent ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_rightZeropotent 0 (h 2)

theorem left_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftUnar ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_leftUnar 0 (h 2)

theorem right_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightUnar ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_rightUnar 0 (h 2)

theorem left_zero :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftZero ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_leftZero 0 (h 2)

theorem right_zero :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightZero ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_rightZero 0 (h 2)

theorem left_autodistributive :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAutodistributive ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_leftAutodistributive 0 (h 2)

theorem right_autodistributive :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAutodistributive ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_rightAutodistributive 0 (h 2)

theorem left_semimedial :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftSemimedial ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_leftSemimedial (x := 0) (y := 1) (by decide) (h 2)

theorem right_semimedial :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightSemimedial ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_rightSemimedial (x := 0) (y := 1) (by decide) (h 2)

theorem medial :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Medial ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_medial (x := 0) (y := 1) (by decide) (h 2)

theorem central :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Central ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_central 0 (h 2)

theorem left_divisible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftDivisible ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_leftDivisible 0 (h 2)

theorem right_divisible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightDivisible ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Strings.not_rightDivisible 0 (h 2)

theorem centerless :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Centerless ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => by
  obtain ⟨e, n, k⟩ := h 1
  have all : ∀ a : Fin 1, a = 0 := by decide
  have c (a : List (Fin 1)) : [0] ++ a = a ++ [0] := by
    have r : a = List.replicate a.length 0 := List.eq_replicate_length.mpr fun b _ => all b
    rw [r, ← List.replicate_succ']; rfl
  exact absurd ((k [0] c).trans (Strings.only n)) (by simp)

theorem centerless_except :
    ∀ (n : ℕ) [NeZero n], n ≠ 1 → Binary.Centerless ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun n _ h => Strings.centerless fun a => by
  have two : 1 < n := by have := NeZero.ne n; omega
  by_cases e : a.val = 0
  · exact ⟨⟨1, two⟩, fun k => by rw [← k] at e; exact absurd e Nat.one_ne_zero⟩
  · exact ⟨⟨0, by omega⟩, fun k => e (by rw [← k])⟩

theorem torsion_free :
    ∀ (n : ℕ) [NeZero n], Binary.TorsionFree ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun _ _ => Repeats.conical (e := []) (fun a => ⟨List.append_nil a, rfl⟩) fun _ _ h => (List.append_eq_nil_iff.mp h).2

theorem radicable :
    ∀ (n : ℕ) [NeZero n], ¬ Binary.Radicable ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun _ _ => Radicable.not_square (a := [0]) fun x h => by
    have h := congrArg List.length h
    have h : (x ++ x).length = 1 := h
    rw [List.length_append] at h; omega

theorem rigid :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Rigid ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  fun h => Symmetries.not_rigid (op := ((· ++ ·) : List (Fin 2) → List (Fin 2) → List (Fin 2))) (List.map (· + 1)) (fun a => by rw [List.map_map, show ((· + 1) ∘ (· + 1) : Fin 2 → Fin 2) = id by decide, List.map_id]) (fun _ _ => List.map_append) (a := [0]) (by decide) (h 2)

end binary.string_n.concat
