import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Strings
import Odbas.Symmetries

/-! (Σ₁*, &) -/

namespace binary.string_1.concat
open Odbas

theorem well_defined :
    Binary.WellDefined ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.wellDefined

theorem closed : Binary.Closed ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.closed

theorem unital : Binary.Unital ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.unital

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.not_weaklyInversible 0

theorem regular : ¬ Binary.Regular ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.not_regular 0

theorem left_cancellative :
    Binary.LeftCancellative ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.leftCancellative

theorem right_cancellative :
    Binary.RightCancellative ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.rightCancellative

theorem associative :
    Binary.Associative ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.associative

theorem commutative :
    Binary.Commutative ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.commutative

theorem anticommutative :
    ¬ Binary.Anticommutative ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.not_anticommutative 0

theorem left_anticommutative :
    ¬ Binary.LeftAnticommutative ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.not_leftAnticommutative 0

theorem right_anticommutative :
    ¬ Binary.RightAnticommutative ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.not_rightAnticommutative 0

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.not_leftAbsorbant 0

theorem right_absorbant :
    ¬ Binary.RightAbsorbant ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.not_rightAbsorbant 0

theorem idempotent :
    ¬ Binary.Idempotent ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.not_idempotent 0

theorem conservative :
    ¬ Binary.Conservative ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.not_conservative 0

theorem unipotent : ¬ Binary.Unipotent ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.not_unipotent 0

theorem periodic : ¬ Binary.Periodic ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.not_periodic 0

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.not_leftZeropotent 0

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.not_rightZeropotent 0

theorem left_unar : ¬ Binary.LeftUnar ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.not_leftUnar 0

theorem right_unar : ¬ Binary.RightUnar ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.not_rightUnar 0

theorem left_zero : ¬ Binary.LeftZero ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.not_leftZero 0

theorem right_zero : ¬ Binary.RightZero ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.not_rightZero 0

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.not_leftAutodistributive 0

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.not_rightAutodistributive 0

theorem central : ¬ Binary.Central ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.not_central 0

theorem left_divisible :
    ¬ Binary.LeftDivisible ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.not_leftDivisible 0

theorem right_divisible :
    ¬ Binary.RightDivisible ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Strings.not_rightDivisible 0

theorem torsion_free : Binary.TorsionFree ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Repeats.conical (e := []) (fun a => ⟨List.append_nil a, rfl⟩) fun _ _ h => (List.append_eq_nil_iff.mp h).2

theorem radicable : ¬ Binary.Radicable ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  Radicable.not_square (a := [0]) fun x h => by
    have h := congrArg List.length h
    have h : (x ++ x).length = 1 := h
    rw [List.length_append] at h; omega

theorem rigid : Binary.Rigid ((· ++ ·) : List (Fin 1) → List (Fin 1) → List (Fin 1)) :=
  fun f g b k h a => by
  -- a word is only a length here
  have same : ∀ a b : List (Fin 1), a.length = b.length → a = b := fun a b h =>
    List.ext_getElem h fun _ _ _ => Subsingleton.elim _ _
  have word (n : ℕ) : (List.replicate n (0 : Fin 1)).length = n := List.length_replicate
  refine same _ _ (?_ : (f a).length = a.length)
  have := Symmetries.counted (f := fun n => (f (List.replicate n 0)).length) (g := fun n => (g (List.replicate n 0)).length)
    (fun n => by
      show (f (List.replicate (g (List.replicate n 0)).length 0)).length = n
      rw [same (List.replicate (g (List.replicate n 0)).length 0) (g (List.replicate n 0)) (word _), k, word])
    (fun m n => by
      show (f (List.replicate (m + n) 0)).length = _
      rw [List.replicate_add, h, List.length_append]) a.length
  rw [← same (List.replicate a.length 0) a (word _)]
  simpa using this

end binary.string_1.concat
