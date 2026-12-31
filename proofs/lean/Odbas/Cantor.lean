import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Cantor's staircase. -/

namespace Odbas

/-- The first stage is a single step, from 0 to 1. Each stage is made of two copies of the previous one,
three times narrower and two times lower. -/
noncomputable def staircase : ℕ → ℝ → ℝ
  | 0, x => if 1 ≤ x then 1 else 0
  | n + 1, x => staircase n (3 * x) / 2 + staircase n (3 * x - 2) / 2

/-- What the stages of the staircase go up to. -/
noncomputable def cantor (x : ℝ) : ℝ := ⨆ n, staircase n x

namespace Cantor
open Filter Topology

theorem step_left {x : ℝ} (h : x < 1) : staircase 0 x = 0 := ite_eq_right (not_le.mpr h)
theorem step_right {x : ℝ} (h : 1 ≤ x) : staircase 0 x = 1 := ite_eq_left h
theorem step (n : ℕ) (x : ℝ) : staircase (n + 1) x = staircase n (3 * x) / 2 + staircase n (3 * x - 2) / 2 := rfl

theorem stage_range (n : ℕ) : ∀ x, 0 ≤ staircase n x ∧ staircase n x ≤ 1 := by
  induction n with
  | zero =>
    intro x
    rcases lt_or_ge x 1 with h | h
    · rw [step_left h]; norm_num
    · rw [step_right h]; norm_num
  | succ n ih => intro x; rw [step]; constructor <;> linarith [ih (3 * x), ih (3 * x - 2)]
theorem stage_left (n : ℕ) : ∀ x ≤ 0, staircase n x = 0 := by
  induction n with
  | zero => intro x h; exact step_left (by linarith)
  | succ n ih => intro x h; rw [step, ih _ (by linarith), ih _ (by linarith)]; norm_num
theorem stage_right (n : ℕ) : ∀ x, 1 ≤ x → staircase n x = 1 := by
  induction n with
  | zero => intro x h; exact step_right h
  | succ n ih => intro x h; rw [step, ih _ (by linarith), ih _ (by linarith)]; norm_num
theorem stage_mono (n : ℕ) : ∀ x y, x ≤ y → staircase n x ≤ staircase n y := by
  induction n with
  | zero =>
    intro x y h
    rcases lt_or_ge x 1 with l | l
    · rw [step_left l]; exact (stage_range 0 y).1
    · rw [step_right l, step_right (l.trans h)]
  | succ n ih =>
    intro x y h; rw [step, step]
    linarith [ih (3 * x) (3 * y) (by linarith), ih (3 * x - 2) (3 * y - 2) (by linarith)]
/-- Each stage is above the previous one. -/
theorem stage_up (n : ℕ) : ∀ x, staircase n x ≤ staircase (n + 1) x := by
  induction n with
  | zero =>
    intro x
    rcases lt_or_ge x 1 with h | h
    · rw [step_left h]; exact (stage_range 1 x).1
    · rw [step_right h, stage_right 1 x h]
  | succ n ih => intro x; rw [step n, step (n + 1)]; linarith [ih (3 * x), ih (3 * x - 2)]

theorem limit (x : ℝ) : Tendsto (fun n => staircase n x) atTop (𝓝 (cantor x)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => stage_up n x)
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (stage_range n x).2⟩

theorem nonneg (x : ℝ) : 0 ≤ cantor x := ge_of_tendsto' (limit x) fun n => (stage_range n x).1
theorem le_one (x : ℝ) : cantor x ≤ 1 := le_of_tendsto' (limit x) fun n => (stage_range n x).2
theorem left {x : ℝ} (h : x ≤ 0) : cantor x = 0 :=
  tendsto_nhds_unique (limit x) (by simp only [stage_left _ x h]; exact tendsto_const_nhds)
theorem right {x : ℝ} (h : 1 ≤ x) : cantor x = 1 :=
  tendsto_nhds_unique (limit x) (by simp only [stage_right _ x h]; exact tendsto_const_nhds)
theorem mono {x y : ℝ} (h : x ≤ y) : cantor x ≤ cantor y :=
  le_of_tendsto_of_tendsto' (limit x) (limit y) fun n => stage_mono n x y h
/-- The whole staircase is made of two copies of itself. -/
theorem copies (x : ℝ) : cantor x = cantor (3 * x) / 2 + cantor (3 * x - 2) / 2 :=
  tendsto_nhds_unique ((limit x).comp (tendsto_add_atTop_nat 1))
    (((limit (3 * x)).div_const 2).add ((limit (3 * x - 2)).div_const 2))
theorem copy_left {x : ℝ} (h : x ≤ 2 / 3) : cantor x = cantor (3 * x) / 2 := by
  rw [copies, left (show 3 * x - 2 ≤ 0 by linarith)]; ring
theorem copy_right {x : ℝ} (h : 1 / 3 ≤ x) : cantor x = 1 / 2 + cantor (3 * x - 2) / 2 := by
  rw [copies, right (show 1 ≤ 3 * x by linarith)]

theorem zero : cantor 0 = 0 := left le_rfl
theorem one : cantor 1 = 1 := right le_rfl
theorem half : cantor (1 / 2) = 1 / 2 := by
  rw [copy_left (by norm_num), right (by norm_num)]
theorem third : cantor (1 / 3) = 1 / 2 := by
  rw [copy_left (by norm_num), right (by norm_num)]
theorem ninth : cantor (1 / 9) = 1 / 4 := by
  rw [copy_left (by norm_num), show (3 : ℝ) * (1 / 9) = 1 / 3 by norm_num, third]; norm_num
/-- 1/4 is on none of the steps: c(1/4) = c(3/4) / 2, and c(3/4) = 1/2 + c(1/4) / 2. -/
theorem quarter : cantor (1 / 4) = 1 / 3 := by
  have a := copy_left (show (1 / 4 : ℝ) ≤ 2 / 3 by norm_num)
  have b := copy_right (show (1 / 3 : ℝ) ≤ 3 * (1 / 4) by norm_num)
  rw [show (3 : ℝ) * (3 * (1 / 4)) - 2 = 1 / 4 by norm_num] at b
  linarith
theorem power (n : ℕ) : cantor ((1 / 3) ^ n) = (1 / 2) ^ n := by
  induction n with
  | zero => simpa using one
  | succ n ih =>
    have : ((1 : ℝ) / 3) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [pow_succ, copy_left (by linarith), show 3 * ((1 / 3 : ℝ) ^ n * (1 / 3)) = (1 / 3) ^ n by ring, ih, pow_succ]
    ring

/-- Over a distance of 1/3ⁿ, it goes up by 1/2ⁿ at most. -/
theorem climb (n : ℕ) : ∀ x y, x ≤ y → y - x ≤ (1 / 3) ^ n → cantor y - cantor x ≤ (1 / 2) ^ n := by
  induction n with
  | zero => intro x y _ _; rw [pow_zero]; linarith [nonneg x, le_one y]
  | succ n ih =>
    intro x y h d
    have : ((1 : ℝ) / 3) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [pow_succ] at d ⊢
    rcases lt_or_ge x (1 / 3) with l | l
    · rw [copy_left (show x ≤ 2 / 3 by linarith), copy_left (show y ≤ 2 / 3 by linarith)]
      linarith [ih (3 * x) (3 * y) (by linarith) (by linarith)]
    · rw [copy_right l, copy_right (l.trans h)]
      linarith [ih (3 * x - 2) (3 * y - 2) (by linarith) (by linarith)]
theorem continuous : Continuous cantor := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨(1 / 3) ^ n, by positivity, fun y h => ?_⟩
  rw [Real.dist_eq, abs_lt] at *
  rcases le_total x y with l | l
  · constructor <;> linarith [climb n x y l (by linarith [h.2]), mono l]
  · constructor <;> linarith [climb n y x l (by linarith [h.1]), mono l]

/-- At 1/3ⁿ the slope from 0 is (3/2)ⁿ, which grows beyond any number. -/
theorem steep : ¬ DifferentiableAt ℝ cantor 0 := fun h => by
  have s := hasDerivAt_iff_tendsto_slope.mp h.hasDerivAt
  have p : Tendsto (fun n : ℕ => ((1 : ℝ) / 3) ^ n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      .of_forall fun n => (by positivity : ((1 : ℝ) / 3) ^ n ≠ 0)⟩
  have t := s.comp p
  have e : slope cantor 0 ∘ (fun n : ℕ => ((1 : ℝ) / 3) ^ n) = fun n => (3 / 2) ^ n := funext fun n => by
    show slope cantor 0 _ = _
    rw [slope_def_field, power, zero, sub_zero, sub_zero, ← div_pow]; norm_num
  rw [e] at t
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)) _ t

/-- c(x + y) ≤ c(x) + c(y): this is shown up to 1/2ⁿ, for each n. When x and y are both over 1/3, each of
c(x) and c(y) is already 1/2. Otherwise, it comes from what holds for the copies, up to twice as much. -/
theorem subadditive (x y : ℝ) : cantor (x + y) ≤ cantor x + cantor y := by
  have all (n : ℕ) : ∀ x y, x ≤ y → cantor (x + y) ≤ cantor x + cantor y + (1 / 2) ^ n := by
    induction n with
    | zero => intro x y _; rw [pow_zero]; linarith [nonneg x, nonneg y, le_one (x + y)]
    | succ n ih =>
      intro x y h
      have both (x y : ℝ) : cantor (x + y) ≤ cantor x + cantor y + (1 / 2) ^ n := by
        rcases le_total x y with l | l
        · exact ih x y l
        · rw [add_comm x, add_comm (cantor x)]; exact ih y x l
      rw [pow_succ]
      rcases le_or_gt y (1 / 3) with v | v
      · rw [copy_left (show x ≤ 2 / 3 by linarith), copy_left (show y ≤ 2 / 3 by linarith),
          copy_left (show x + y ≤ 2 / 3 by linarith), mul_add]
        linarith [both (3 * x) (3 * y)]
      · rcases le_or_gt x (1 / 3) with u | u
        · rw [copy_left (show x ≤ 2 / 3 by linarith), copy_right v.le]
          have := both (3 * x) (3 * y - 2)
          have c := copies (x + y)
          rw [show 3 * (x + y) - 2 = 3 * x + (3 * y - 2) by ring] at c
          linarith [le_one (3 * (x + y))]
        · rw [copy_right u.le, copy_right v.le]
          have : (0 : ℝ) < (1 / 2) ^ n := by positivity
          linarith [le_one (x + y), nonneg (3 * x - 2), nonneg (3 * y - 2)]
  have t : Tendsto (fun n : ℕ => cantor x + cantor y + (1 / 2 : ℝ) ^ n) atTop (𝓝 (cantor x + cantor y + 0)) :=
    tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [add_zero] at t
  refine ge_of_tendsto' t fun n => ?_
  rcases le_total x y with l | l
  · exact all n x y l
  · rw [add_comm x, add_comm (cantor x)]; exact all n y x l

end Cantor
end Odbas
