import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Odbas.Averages

/-! Proofs for the geometric mean, √(ab). For positive numbers it is an arithmetic mean, seen through
logarithms. With 0, it is 0 as soon as one of the two numbers is. -/

namespace Odbas.GeometricMeans
set_option linter.unusedSectionVars false
open Binary

/-- `v` is the number itself. -/
structure Geometric {S : Type*} (f : S → S → S) (v : S → ℝ) : Prop where
  injective : ∀ {a b}, v a = v b → a = b
  same : ∀ a b, v (f a b) = √(v a * v b)

variable {S : Type*} {f : S → S → S} {v : S → ℝ} (g : Geometric f v)
include g

theorem Geometric.mean (positive : ∀ a, 0 < v a) {p q : S} (two : p ≠ q) :
    Averages.Mean f (fun a => Real.log (v a)) p q where
  injective h := g.injective (Real.log_injOn_pos (positive _) (positive _) h)
  same a b := by
    show Real.log (v (f a b)) = _
    rw [g.same, Real.log_sqrt (mul_pos (positive a) (positive b)).le,
      Real.log_mul (positive a).ne' (positive b).ne']
  two := two

theorem Geometric.average (positive : ∀ a, 0 ≤ v a) : Averages.Average f where
  commutative a b := g.injective (by rw [g.same, g.same, mul_comm])
  idempotent a := g.injective (by rw [g.same, Real.sqrt_mul_self (positive a)])
  medial a b c d := g.injective (by
    simp only [g.same]
    rw [← Real.sqrt_mul (mul_nonneg (positive a) (positive b)),
      ← Real.sqrt_mul (mul_nonneg (positive a) (positive c)), mul_mul_mul_comm])

theorem Geometric.zeroed (positive : ∀ a, 0 ≤ v a) {zero p q : S} (h : v zero = 0) (hp : p ≠ zero)
    (hq : q ≠ zero) (two : p ≠ q) : Averages.Zeroed f zero p q where
  average := g.average positive
  takes a := g.injective (by rw [g.same, h, zero_mul, Real.sqrt_zero])
  cancel {a b c} n k := g.injective <| by
    have k := congrArg v k
    rw [g.same, g.same, Real.sqrt_inj (mul_nonneg (positive a) (positive b))
      (mul_nonneg (positive a) (positive c))] at k
    exact mul_left_cancel₀ (fun e => n (g.injective (e.trans h.symm))) k
  one := hp
  half := hq
  two := two

end Odbas.GeometricMeans
