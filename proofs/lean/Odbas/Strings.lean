import Mathlib.Data.List.Basic
import Odbas.Binary

/-! What holds for the words over any alphabet, and what fails as soon as there is one letter, or
two. A word is a list of letters, and `++` writes a word after another. -/

namespace Odbas.Strings
open Binary
variable {A : Type*}

/-! ### Over any alphabet -/

theorem closed : Closed ((· ++ ·) : List A → List A → List A) := fun _ _ => ⟨_, rfl⟩
theorem wellDefined : WellDefined ((· ++ ·) : List A → List A → List A) := by
  rintro a b c d rfl rfl; rfl
theorem associative : Associative ((· ++ ·) : List A → List A → List A) := List.append_assoc
theorem neutral : Neutral ((· ++ ·) : List A → List A → List A) [] := fun a =>
  ⟨List.append_nil a, List.nil_append a⟩
theorem only {e : List A} (h : Neutral ((· ++ ·) : List A → List A → List A) e) : e = [] :=
  (List.nil_append e).symm.trans (h []).1
/-- With two letters, a word that commutes with each letter cannot begin. -/
theorem centerless (h : ∀ a : A, ∃ b, b ≠ a) :
    Centerless ((· ++ ·) : List A → List A → List A) := ⟨[], neutral, fun z c => by
  cases z with
  | nil => rfl
  | cons a t =>
    obtain ⟨b, n⟩ := h a
    exact (n (List.cons.inj (c [b])).1.symm).elim⟩
theorem unital : Unital ((· ++ ·) : List A → List A → List A) := ⟨[], neutral, fun _ => only⟩
theorem leftCancellative : LeftCancellative ((· ++ ·) : List A → List A → List A) :=
  fun _ _ _ => List.append_cancel_left
theorem rightCancellative : RightCancellative ((· ++ ·) : List A → List A → List A) :=
  fun _ _ _ => List.append_cancel_right

/-! ### With a letter: a word can get longer, and never shorter -/

section
variable (x : A)
include x

theorem not_weaklyInversible : ¬ WeaklyInversible ((· ++ ·) : List A → List A → List A) :=
  fun ⟨e, n, i⟩ => by
    have zero : e = [] := n.elim (fun h => (List.append_nil e).symm.trans (h []))
      fun h => (List.nil_append e).symm.trans (h [])
    obtain ⟨b, h, _⟩ := i [x]
    have h : [x] ++ b = e := h
    rw [zero] at h; simp at h
theorem not_regular : ¬ Regular ((· ++ ·) : List A → List A → List A) := fun h => by
  obtain ⟨b, h⟩ := h [x]
  have := congrArg List.length h; simp at this
theorem not_periodic : ¬ Periodic ((· ++ ·) : List A → List A → List A) := fun ⟨e, n, p⟩ => by
  obtain ⟨n', hn⟩ := p [x]
  rw [only n] at hn
  cases n' <;> simp [power] at hn
theorem not_anticommutative : ¬ Anticommutative ((· ++ ·) : List A → List A → List A) :=
  fun ⟨e, n, k⟩ => by
    have k := k [x] []
    rw [only n] at k; simp at k
theorem not_leftAnticommutative : ¬ LeftAnticommutative ((· ++ ·) : List A → List A → List A) :=
  fun ⟨e, n, k⟩ => by
    obtain ⟨c, ⟨h, _⟩, _⟩ := k [x]
    rw [only n] at h; simp at h
theorem not_rightAnticommutative : ¬ RightAnticommutative ((· ++ ·) : List A → List A → List A) :=
  fun ⟨e, n, k⟩ => by
    obtain ⟨c, ⟨h, _⟩, _⟩ := k [x]
    rw [only n] at h; simp at h
theorem not_leftAbsorbant : ¬ LeftAbsorbant ((· ++ ·) : List A → List A → List A) :=
  fun ⟨z, h⟩ => by have := h [x]; simp at this
theorem not_rightAbsorbant : ¬ RightAbsorbant ((· ++ ·) : List A → List A → List A) :=
  fun ⟨z, h⟩ => by have := h [x]; simp at this
theorem not_idempotent : ¬ Idempotent ((· ++ ·) : List A → List A → List A) := fun h => by
  have := h [x]; simp at this
theorem not_conservative : ¬ Conservative ((· ++ ·) : List A → List A → List A) := fun h => by
  have := h [x] [x]; simp at this
theorem not_unipotent : ¬ Unipotent ((· ++ ·) : List A → List A → List A) := fun h => by
  have := h [x] []; simp at this
theorem not_leftZeropotent : ¬ LeftZeropotent ((· ++ ·) : List A → List A → List A) := fun h => by
  have := h [] [x]; simp at this
theorem not_rightZeropotent : ¬ RightZeropotent ((· ++ ·) : List A → List A → List A) :=
  fun h => by have := h [] [x]; simp at this
theorem not_leftUnar : ¬ LeftUnar ((· ++ ·) : List A → List A → List A) := fun h => by
  have := h [] [x] []; simp at this
theorem not_rightUnar : ¬ RightUnar ((· ++ ·) : List A → List A → List A) := fun h => by
  have := h [] [x] []; simp at this
theorem not_leftZero : ¬ LeftZero ((· ++ ·) : List A → List A → List A) := fun h => by
  have := h [] [x]; simp at this
theorem not_rightZero : ¬ RightZero ((· ++ ·) : List A → List A → List A) := fun h => by
  have := h [x] []; simp at this
theorem not_leftAutodistributive : ¬ LeftAutodistributive ((· ++ ·) : List A → List A → List A) :=
  fun h => by have := h [x] [] []; simp at this
theorem not_rightAutodistributive :
    ¬ RightAutodistributive ((· ++ ·) : List A → List A → List A) := fun h => by
  have := h [x] [] []; simp at this
theorem not_central : ¬ Central ((· ++ ·) : List A → List A → List A) := fun h => by
  have := h [x] [] []; simp at this
theorem not_leftDivisible : ¬ LeftDivisible ((· ++ ·) : List A → List A → List A) := fun h => by
  obtain ⟨b, h, _⟩ := h [x] []; simp at h
theorem not_rightDivisible : ¬ RightDivisible ((· ++ ·) : List A → List A → List A) := fun h => by
  obtain ⟨b, h, _⟩ := h [x] []; simp at h

end

/-! ### With two letters: xy is not yx -/

section
variable {x y : A} (n : x ≠ y)
include n

theorem not_commutative : ¬ Commutative ((· ++ ·) : List A → List A → List A) := fun h => by
  have := h [x] [y]; simp [n] at this
theorem not_leftSemimedial : ¬ LeftSemimedial ((· ++ ·) : List A → List A → List A) := fun h => by
  have := h [x] [y] []; simp [n] at this
theorem not_rightSemimedial : ¬ RightSemimedial ((· ++ ·) : List A → List A → List A) :=
  fun h => by have := h [x] [] [y]; simp [n.symm] at this
theorem not_medial : ¬ Medial ((· ++ ·) : List A → List A → List A) := fun h =>
  not_leftSemimedial n fun a b c => h a a b c

end

/-- With a single letter, only the length of a word matters. -/
theorem commutative [Subsingleton A] : Commutative ((· ++ ·) : List A → List A → List A) :=
  fun a b => List.ext_getElem (by simp [Nat.add_comm]) fun _ _ _ => Subsingleton.elim _ _

end Odbas.Strings
