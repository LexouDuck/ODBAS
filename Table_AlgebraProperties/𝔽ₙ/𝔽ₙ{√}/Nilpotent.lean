import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Basic

-- Abstract structure Fn with sqrt operation
structure FnSqrt (α : Type) where
  sqrt : α → α
  zero : α

namespace FnSqrt

variable {α : Type} (F : FnSqrt α)

-- Define iteration of sqrt
def sqrtIter : ℕ → α → α
  | 0, x   => x
  | n+1, x => F.sqrt (sqrtIter n x)

-- Nilpotent property: there exists some k such that k-th iterate = zero
def Nilpotent (k : ℕ) : Prop :=
  ∀ x : α, F.sqrtIter k x = F.zero

-- Example theorem: if Nilpotent k holds, then all further iterations also vanish
theorem nilpotent_stable {k : ℕ} (h : F.Nilpotent k) :
    ∀ m ≥ k, ∀ x : α, F.sqrtIter m x = F.zero := by
  intro m hm x
  induction' hm with m hm ih
  · exact h x
  · specialize ih x
    simp [sqrtIter, ih]

end FnSqrt
