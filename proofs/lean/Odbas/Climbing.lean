import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Defs
import Odbas.Unary

/-! Functions on ordered numbers that are strictly increasing, or that are always above the diagonal. -/

namespace Odbas.Climbing
open Unary
variable {K : Type*}

section
variable [LinearOrder K] {f : K → K} (m : StrictMono f)
include m

theorem increasing : Increasing f := fun _ _ h => m.monotone h
theorem strictlyIncreasing : StrictlyIncreasing f := fun _ _ h => m h
theorem injective : Unary.Injective f := fun _ _ n h => n (m.injective h)
theorem not_constant {a b : K} (h : a < b) : ¬ Constant f := fun k => (m h).ne (k a b)
theorem not_decreasing {a b : K} (h : a < b) : ¬ Decreasing f := fun k => (k a b h.le).not_gt (m h)
theorem not_strictlyDecreasing {a b : K} (h : a < b) : ¬ StrictlyDecreasing f := fun k => (k a b h).not_gt (m h)
theorem not_unipotent {a b : K} (h : a < b) : ¬ Unipotent f := fun k => (m (m h)).ne (k a b)
theorem not_idempotent {a : K} (h : f a ≠ a) : ¬ Idempotent f := fun k => h (m.injective (k a))
theorem not_involutive {a : K} (h : f a ≠ a) : ¬ Involutive f := fun k => by
  rcases lt_or_gt_of_ne h with l | l
  · have := m l; rw [k a] at this; exact l.not_gt this
  · have := m l; rw [k a] at this; exact l.not_gt this
/-- From a number that moves, it goes on in the same direction, and never comes back. -/
theorem not_potent {a : K} (h : f a ≠ a) : ¬ Potent f := fun k => by
  obtain ⟨n, k⟩ := k a
  rcases lt_or_gt_of_ne h with l | l
  · have : ∀ n, power f a (n + 2) < f a := fun n => by
      induction n with
      | zero => exact m l
      | succ n ih => exact (m ih).trans (m l)
    exact (this n).ne k
  · have : ∀ n, f a < power f a (n + 2) := fun n => by
      induction n with
      | zero => exact m l
      | succ n ih => exact (m l).trans (m ih)
    exact (this n).ne' k
end

section
variable [Ring K] [LinearOrder K] [IsStrictOrderedRing K] {f : K → K} (m : StrictMono f)
include m
theorem not_periodic : ¬ Periodic f := fun ⟨_, n, h⟩ => n (add_eq_left.mp (m.injective (h 0)))
theorem not_even : ¬ Unary.Even f := fun h =>
  (m (show (-1 : K) < 1 from (neg_lt_zero.mpr zero_lt_one).trans zero_lt_one)).ne (h 1)
end

/-! ### f(x) is always above x -/

variable [LinearOrder K] {f : K → K} (h : ∀ x, x < f x)
include h
theorem antiIdentity : AntiIdentity f := fun x => (h x).ne'
theorem above_not_potent (a : K) : ¬ Potent f := fun k => by
  have : ∀ n, f a ≤ power f a (n + 1) := fun n => by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (h _).le
  obtain ⟨n, k⟩ := k a
  exact ((this n).trans_lt (h _)).ne' k

end Odbas.Climbing
