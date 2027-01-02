import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Bounds
import Odbas.ComplexOrbits
import Odbas.ExactRoots
import Odbas.Gamma
import Odbas.RationalSlopes
import Odbas.Steepness
import Odbas.SumsProducts

/-! (ℚ, Γ) -/

namespace unary.rat.gamma
open Odbas

private theorem v1 : (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) 1 1 := ⟨by norm_num, by push_cast; exact Gamma.one⟩
private theorem v2 : (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) 2 1 := ⟨by norm_num, by push_cast; exact Gamma.two⟩
private theorem v3 : (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) 3 2 := ⟨by norm_num, by push_cast; exact Gamma.three⟩
private theorem v4 : (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) 4 6 := ⟨by norm_num, by push_cast; exact Gamma.four⟩
private theorem v0 (x : ℚ) : ¬ (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) 0 x := fun ⟨n, h⟩ =>
  n (by rw [Rat.cast_zero, Real.Gamma_zero] at h; exact_mod_cast h.symm)
private theorem half (x : ℚ) : ¬ (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) (3 / 2) x := fun ⟨_, h⟩ =>
  Gamma.sqrt_pi x (by rw [← Gamma.three_halves, ← h]; push_cast; rfl)

theorem well_defined :
    PartialUnary.WellDefined (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) := by
  rintro a _ x y rfl ⟨_, h⟩ ⟨_, k⟩; exact_mod_cast h.symm.trans k

theorem closed : ¬ PartialUnary.Closed (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  fun h => (h 0).elim v0

theorem identity : ¬ PartialUnary.Identity (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  fun h => v0 0 (h 0)

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  fun h => (h 0).elim fun x k => v0 x k.1

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) := ⟨1, v1⟩

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  fun h => h 1 v1

theorem constant : ¬ PartialUnary.Constant (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  fun h => v0 1 ((h 1 0 1).mp v1)

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) := fun h => by
  -- Γ(Γ(4)) = Γ(6) = 5!, and Γ(4) = 6
  obtain ⟨x, k, _, l⟩ := (h 4 6).mpr v4
  obtain rfl := well_defined _ _ _ _ rfl k v4
  obtain ⟨m, m7, e⟩ := Gamma.up (le_refl 6)
  have : m = 6 := by exact_mod_cast (e.symm.trans (by exact_mod_cast l) : (m : ℝ) = 6)
  omega

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  fun h => by obtain ⟨x, k, _⟩ := (h 1 0 1).mp ⟨1, v1, v1⟩; exact v0 x k

theorem potent : ¬ PartialUnary.Potent (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  fun h => by
  -- 4, 6, 120… never goes back down
  obtain ⟨n, h⟩ := h 4
  have up : ∀ n v, PartialUnary.Power (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) 4 (n + 1) v → ∃ m : ℕ, 6 ≤ m ∧ v = m := fun n => by
    induction n with
    | zero => rintro v ⟨x, rfl, _, k⟩; exact ⟨6, le_rfl, by exact well_defined _ _ _ _ rfl ⟨‹_›, k⟩ v4⟩
    | succ n ih =>
      rintro v ⟨y, k, _, l⟩
      obtain ⟨m, m6, rfl⟩ := ih y k
      obtain ⟨q, q7, e⟩ := Gamma.up m6
      exact ⟨q, by omega, by exact_mod_cast (l.symm.trans (by push_cast; exact e) : (v : ℝ) = q)⟩
  obtain ⟨y, k, _, l⟩ := (h 6).mpr v4
  obtain ⟨m, m6, rfl⟩ := up n y k
  obtain ⟨q, q7, e⟩ := Gamma.up m6
  have : q = 6 := by exact_mod_cast (e.symm.trans (by exact_mod_cast l) : (q : ℝ) = 6)
  omega

theorem injective :
    ¬ PartialUnary.Injective (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  fun h => absurd (h 1 2 1 v1 v2) (by norm_num)

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  fun h => by obtain ⟨x, h, _⟩ := h 0; exact h rfl

theorem strictly_increasing :
    ¬ PartialUnary.StrictlyIncreasing (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  fun h => absurd (h _ _ _ _ v1 v2 (by norm_num)) (by norm_num)

theorem decreasing :
    ¬ PartialUnary.Decreasing (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  fun h => absurd (h _ _ _ _ v1 v3 (by norm_num)) (by norm_num)

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  fun h => absurd (h _ _ _ _ v1 v2 (by norm_num)) (by norm_num)

theorem even : ¬ PartialUnary.Even (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  fun h => (h _ _ v1).1 (by have := (h _ _ v1).2; push_cast at this; rw [Gamma.minus_one] at this; exact_mod_cast this.symm)

theorem odd : ¬ PartialUnary.Odd (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  fun h => by have := (h _ _ v1).2; push_cast at this; rw [Gamma.minus_one] at this; norm_num at this

theorem periodic : ¬ PartialUnary.Periodic (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  fun ⟨p, n, h⟩ => by
  -- after enough periods, 1 would come to a whole number below 1, where Γ is not defined
  have many (k : ℕ) : (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) (1 + k * p) 1 ∧ (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) (1 - k * p) 1 := by
    induction k with
    | zero => simpa using v1
    | succ k ih =>
      constructor
      · have := (h _ _).mp ih.1; push_cast; rwa [add_assoc, ← add_one_mul] at this
      · refine (h _ _).mpr ?_
        rw [show 1 - ((k + 1 : ℕ) : ℚ) * p + p = 1 - k * p by push_cast; ring]; exact ih.2
  have whole : p.den * p = p.num := by rw [mul_comm]; exact Rat.mul_den_eq_num p
  have low (m : ℤ) (l : m ≤ 0) : ¬ (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) m 1 := fun ⟨_, k⟩ => by
    obtain ⟨j, rfl⟩ := Int.exists_eq_neg_ofNat l
    push_cast at k; rw [Real.Gamma_neg_nat_eq_zero] at k; norm_num at k
  have num : p.num ≠ 0 := Rat.num_ne_zero.mpr n
  have := many p.den
  rw [whole] at this
  rcases lt_or_gt_of_ne num with l | l
  · exact low (1 + p.num) (by omega) (by push_cast; exact this.1)
  · exact low (1 - p.num) (by omega) (by push_cast at this ⊢; exact this.2)

theorem additive : ¬ PartialUnary.Additive (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  fun h => by
  have := (h _ _ _ _ v2 v2).2; push_cast at this
  rw [show (2 + 2 : ℝ) = 4 by norm_num, Gamma.four] at this; norm_num at this

theorem subadditive :
    ¬ PartialUnary.Subadditive (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) := fun h => by
  obtain ⟨v, k, l⟩ := h _ _ _ _ v2 v2
  rw [show (2 + 2 : ℚ) = 4 by norm_num] at k
  rw [well_defined _ _ _ _ rfl k v4] at l; norm_num at l

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  fun h => by
  have := (h _ _ _ _ v2 v2).2; push_cast at this
  rw [show (2 * 2 : ℝ) = 4 by norm_num, Gamma.four] at this; norm_num at this

theorem convex : ¬ PartialUnary.Convex (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  fun h => by
  -- Γ(3/2) is √π / 2
  obtain ⟨v, k, _⟩ := h 1 2 (1 / 2) _ _ v1 v2 (by norm_num)
  rw [show (1 / 2 * 1 + (1 - 1 / 2) * 2 : ℚ) = 3 / 2 by norm_num] at k; exact half v k

theorem continuous :
    PartialUnary.Continuous (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  ExactRoots.continuous_of_real (g := Real.Gamma) (fun _ _ h => h.2) fun a x h =>
  (Gamma.regular.at' (a : ℝ) (by rw [h.2]; exact_mod_cast h.1)).continuousAt

theorem eventually_periodic :
    ¬ PartialUnary.EventuallyPeriodic (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  Orbits.gamma well_defined (Nat.cast : ℕ → ℚ) Nat.cast_injective fun n h =>
    ⟨by exact_mod_cast (Nat.factorial_pos _).ne', by exact_mod_cast Orbits.gamma_up h⟩

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  SumsProducts.partial_exponential (a := 2) (b := 2) (x := 1) (y := 1) ⟨by norm_num, by simp [Gamma.two]⟩ ⟨by norm_num, by simp [Gamma.two]⟩ fun h => by
    have h := h.2; push_cast at h; rw [show (2 + 2 : ℝ) = 4 by norm_num, Gamma.four] at h; norm_num at h

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  SumsProducts.partial_logarithmic_one well_defined v1 one_ne_zero

theorem extensive : ¬ PartialUnary.Extensive (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  fun h => absurd (h 2 1 ⟨one_ne_zero, by push_cast; exact Gamma.two⟩) (by norm_num)

theorem superadditive :
    ¬ PartialUnary.Superadditive (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  fun h => by
  have one : Real.Gamma ((1 : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by push_cast; exact Real.Gamma_one
  obtain ⟨v, ⟨_, k⟩, l⟩ := h 1 1 1 1 ⟨one_ne_zero, one⟩ ⟨one_ne_zero, one⟩
  have two : Real.Gamma ((1 + 1 : ℚ) : ℝ) = 1 := by push_cast; rw [one_add_one_eq_two]; exact Gamma.two
  rw [two] at k
  have k : (1 : ℚ) = v := by exact_mod_cast k
  linarith

theorem bounded : ¬ PartialUnary.Bounded (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  Bounds.not_bounded_part fun n => by
    have e : Real.Gamma (((⌈n⌉₊ + 2 : ℕ) : ℚ) : ℝ) = (((⌈n⌉₊ + 1).factorial : ℕ) : ℚ) := by
      have := Real.Gamma_nat_eq_factorial (⌈n⌉₊ + 1); push_cast at this ⊢; rw [← this]; congr 1; ring
    refine ⟨((⌈n⌉₊ + 2 : ℕ) : ℚ), ((⌈n⌉₊ + 1).factorial : ℕ), ?_, ?_⟩
    · exact ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _), e⟩
    · have : ((⌈n⌉₊ + 1 : ℕ) : ℚ) ≤ ((⌈n⌉₊ + 1).factorial : ℕ) := by exact_mod_cast Nat.self_le_factorial _
      push_cast at this ⊢; linarith [Nat.le_ceil n]

theorem concave : ¬ PartialUnary.Concave (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  fun h => by
  obtain ⟨v, k, l⟩ := h 1 3 (1 / 2) 1 2 ⟨one_ne_zero, by push_cast; exact Real.Gamma_one⟩ ⟨two_ne_zero, by push_cast; exact Gamma.three⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨_, k⟩ := k
  rw [show ((1 / 2 * 1 + (1 - 1 / 2) * 3 : ℚ) : ℝ) = 2 by norm_num, Gamma.two] at k
  have k : (1 : ℚ) = v := by exact_mod_cast k
  linarith

theorem isometry : ¬ PartialUnary.Isometry (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  Steepness.not_isometry_part (a := 1) (x := 1) ⟨one_ne_zero, by push_cast; exact Real.Gamma_one⟩ (b := 2) (y := 1) ⟨one_ne_zero, by push_cast; exact Gamma.two⟩ (by norm_num [Rat.dist_eq])

theorem lipschitz : ¬ PartialUnary.Lipschitz (fun a b => b ≠ 0 ∧ Real.Gamma a = b : ℚ → ℚ → Prop) :=
  RationalSlopes.gamma

end unary.rat.gamma
