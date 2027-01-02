import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Odbas.Cantor
import Odbas.Domains
import Odbas.FixedPoints
import Odbas.Gamma
import Odbas.Orbits

/-! Which functions on the real numbers are eventually periodic. -/

namespace Odbas.Orbits
open Domains

/-! ### tan and the others like it: some orbits go through all the branches -/

/-- When each g(n) leads from one interval back to the one before, some sequence is in all of them. -/
theorem nested (J : ℕ → Set ℝ) (c : ∀ n, IsCompact (J n)) (e : ∀ n, (J n).Nonempty) (g : ℕ → ℝ → ℝ) (hg : ∀ n, Continuous (g n))
    (m : ∀ n, ∀ y ∈ J (n + 1), g n y ∈ J n) : ∃ x : ℕ → ℝ, ∀ n, x n ∈ J n ∧ x n = g n (x (n + 1)) := by
  let K (N : ℕ) : Set (ℕ → ℝ) := Set.pi Set.univ J ∩ {x | ∀ n < N, x n = g n (x (n + 1))}
  have closed (N : ℕ) : IsClosed {x : ℕ → ℝ | ∀ n < N, x n = g n (x (n + 1))} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_eq (continuous_apply n) ((hg n).comp (continuous_apply (n + 1)))
  have some (N : ℕ) : ∀ y ∈ J N, ∃ x ∈ K N, x N = y := by
    choose z hz using e
    induction N with
    | zero =>
      intro y hy
      refine ⟨Function.update z 0 y, ⟨fun n _ => ?_, fun n h => absurd h (Nat.not_lt_zero n)⟩, Function.update_self ..⟩
      rcases eq_or_ne n 0 with rfl | h
      · rwa [Function.update_self]
      · rw [Function.update_of_ne h]; exact hz n
    | succ N ih =>
      intro y hy
      obtain ⟨x, ⟨p, q⟩, h⟩ := ih (g N y) (m N y hy)
      refine ⟨Function.update x (N + 1) y, ⟨fun n _ => ?_, fun n l => ?_⟩, Function.update_self ..⟩
      · rcases eq_or_ne n (N + 1) with rfl | h
        · rwa [Function.update_self]
        · rw [Function.update_of_ne h]; exact p n trivial
      · rw [Function.update_of_ne (by omega)]
        rcases eq_or_ne n N with rfl | k
        · rw [Function.update_self, h]
        · rw [Function.update_of_ne (by omega)]; exact q n (by omega)
  have all : (⋂ N, K N).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K (fun N => ?_) (fun N => ?_) ?_ fun N => ?_
    · exact fun x ⟨p, q⟩ => ⟨p, fun n h => q n (by omega)⟩
    · obtain ⟨y, hy⟩ := e N; obtain ⟨x, hx, _⟩ := some N y hy; exact ⟨x, hx⟩
    · exact (isCompact_univ_pi c).inter_right (closed 0)
    · exact (isClosed_set_pi fun n _ => (c n).isClosed).inter (closed N)
  obtain ⟨x, hx⟩ := all
  have hx := Set.mem_iInter.mp hx
  exact ⟨x, fun n => ⟨(hx 0).1 n trivial, (hx (n + 1)).2 n (by omega)⟩⟩

/-- With one interval for each turn of length t, all of them are different. -/
theorem turns {f : ℝ → ℝ → Prop} (w : PartialUnary.WellDefined f) {t l : ℝ} (t0 : 0 < l) (lt : l < t) (g : ℕ → ℝ → ℝ)
    (hg : ∀ n, Continuous (g n)) (m : ∀ (n : ℕ) (y : ℝ), t * (n + 2) ≤ y → t * (n + 1) ≤ g n y ∧ g n y ≤ t * (n + 1) + l)
    (back : ∀ (n : ℕ) (y : ℝ), t * (n + 2) ≤ y → f (g n y) y) :
    ∃ x : ℕ → ℝ, (∀ n, f (x n) (x (n + 1))) ∧ Function.Injective x := by
  obtain ⟨x, h⟩ := nested (fun n => Set.Icc (t * (n + 1)) (t * (n + 1) + l)) (fun _ => isCompact_Icc)
    (fun _ => Set.nonempty_Icc.mpr (by linarith)) g hg fun n y hy => m n y (by have := hy.1; push_cast at this; linarith)
  refine ⟨x, fun n => ?_, ?_⟩
  · have := back n (x (n + 1)) (by have := (h (n + 1)).1.1; push_cast at this; linarith)
    rwa [← (h n).2] at this
  · have : StrictMono x := strictMono_nat_of_lt_succ fun n => by
      have a := (h n).1.2; have b := (h (n + 1)).1.1; push_cast at b; linarith
    exact this.injective

open Real
theorem tan_orbit : ∃ x : ℕ → ℝ, (∀ n, cos (x n) ≠ 0 ∧ tan (x n) = x (n + 1)) ∧ Function.Injective x := by
  have p := pi_pos
  refine turns (f := fun a b => cos a ≠ 0 ∧ tan a = b) (wellDefined (D := fun a => cos a ≠ 0) (g := tan)) (l := π / 2) (t := π) (by positivity) (by linarith)
    (fun n y => (n + 1 : ℕ) * π + arctan y) (fun n => by fun_prop) (fun n y h => ?_) fun n y h => ?_
  · have := arctan_lt_pi_div_two y
    have : 0 ≤ arctan y := arctan_nonneg.mpr (by nlinarith [n.cast_nonneg (α := ℝ)])
    push_cast; constructor <;> linarith
  · rw [add_comm]
    have : tan (arctan y + (n + 1 : ℕ) * π) = y := by rw [tan_add_nat_mul_pi, tan_arctan]
    refine ⟨fun e => ?_, this⟩
    rw [tan_eq_sin_div_cos, e, div_zero] at this
    nlinarith [n.cast_nonneg (α := ℝ)]
theorem cot_orbit : ∃ x : ℕ → ℝ, (∀ n, sin (x n) ≠ 0 ∧ cos (x n) / sin (x n) = x (n + 1)) ∧ Function.Injective x := by
  have p := pi_pos
  refine turns (f := fun a b => sin a ≠ 0 ∧ cos a / sin a = b) (wellDefined (D := fun a => sin a ≠ 0) (g := fun a => cos a / sin a)) (l := π / 2) (t := π)
    (by positivity) (by linarith) (fun n y => (n + 1 : ℕ) * π + (π / 2 - arctan y)) (fun n => by fun_prop) (fun n y h => ?_) fun n y h => ?_
  · have := arctan_lt_pi_div_two y
    have : 0 ≤ arctan y := arctan_nonneg.mpr (by nlinarith [n.cast_nonneg (α := ℝ)])
    push_cast; constructor <;> linarith
  · rw [add_comm]
    have c := cos_arctan_pos y
    have s : sin (π / 2 - arctan y + (n + 1 : ℕ) * π) = (-1) ^ (n + 1) * cos (arctan y) := by rw [sin_add_nat_mul_pi, sin_pi_div_two_sub]
    have k : cos (π / 2 - arctan y + (n + 1 : ℕ) * π) = (-1) ^ (n + 1) * sin (arctan y) := by rw [cos_add_nat_mul_pi, cos_pi_div_two_sub]
    have u : ((-1 : ℝ)) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [s, k]
    exact ⟨mul_ne_zero u c.ne', by rw [mul_div_mul_left _ _ u, ← tan_eq_sin_div_cos, tan_arctan]⟩
private theorem far (n : ℕ) {y : ℝ} (h : 2 * π * (n + 2) ≤ y) : 1 < y := by
  nlinarith [pi_gt_three, n.cast_nonneg (α := ℝ)]
theorem sec_orbit : ∃ x : ℕ → ℝ, (∀ n, cos (x n) ≠ 0 ∧ (cos (x n))⁻¹ = x (n + 1)) ∧ Function.Injective x := by
  have p := pi_pos
  refine turns (f := fun a b => cos a ≠ 0 ∧ (cos a)⁻¹ = b) (wellDefined (D := fun a => cos a ≠ 0) (g := fun a => (cos a)⁻¹)) (l := π / 2) (t := 2 * π)
    (by positivity) (by linarith) (fun n y => arccos (max y 1)⁻¹ + (n + 1 : ℕ) * (2 * π))
    (fun n => (continuous_arccos.comp ((continuous_id.max continuous_const).inv₀ fun y => (lt_of_lt_of_le one_pos (le_max_right y 1)).ne')).add continuous_const)
    (fun n y h => ?_) fun n y h => ?_
  · have y1 := far n h
    rw [max_eq_left y1.le]
    have := arccos_nonneg y⁻¹
    have : arccos y⁻¹ ≤ π / 2 := arccos_le_pi_div_two.mpr (by positivity)
    push_cast; constructor <;> linarith
  · have y1 := far n h
    have i : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ y1.le
    have i0 : 0 < y⁻¹ := by positivity
    have i' : -1 ≤ y⁻¹ := by linarith
    have : cos (arccos (max y 1)⁻¹ + (n + 1 : ℕ) * (2 * π)) = y⁻¹ := by
      rw [cos_add_nat_mul_two_pi, max_eq_left y1.le, cos_arccos i' i]
    rw [this]; exact ⟨by positivity, inv_inv y⟩
theorem csc_orbit : ∃ x : ℕ → ℝ, (∀ n, sin (x n) ≠ 0 ∧ (sin (x n))⁻¹ = x (n + 1)) ∧ Function.Injective x := by
  have p := pi_pos
  refine turns (f := fun a b => sin a ≠ 0 ∧ (sin a)⁻¹ = b) (wellDefined (D := fun a => sin a ≠ 0) (g := fun a => (sin a)⁻¹)) (l := π / 2) (t := 2 * π)
    (by positivity) (by linarith) (fun n y => arcsin (max y 1)⁻¹ + (n + 1 : ℕ) * (2 * π))
    (fun n => (continuous_arcsin.comp ((continuous_id.max continuous_const).inv₀ fun y => (lt_of_lt_of_le one_pos (le_max_right y 1)).ne')).add continuous_const)
    (fun n y h => ?_) fun n y h => ?_
  · have y1 := far n h
    rw [max_eq_left y1.le]
    have := arcsin_le_pi_div_two y⁻¹
    have : 0 ≤ arcsin y⁻¹ := arcsin_nonneg.mpr (by positivity)
    push_cast; constructor <;> linarith
  · have y1 := far n h
    have i : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ y1.le
    have i0 : 0 < y⁻¹ := by positivity
    have i' : -1 ≤ y⁻¹ := by linarith
    have : sin (arcsin (max y 1)⁻¹ + (n + 1 : ℕ) * (2 * π)) = y⁻¹ := by
      rw [sin_add_nat_mul_two_pi, max_eq_left y1.le, sin_arcsin i' i]
    rw [this]; exact ⟨by positivity, inv_inv y⟩

/-! ### Γ, from 4: 3! = 6, 5! = 120… -/

theorem factorial_up {n : ℕ} (h : 4 ≤ n) : n < (n - 1).factorial := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have a := Nat.factorial_pos (k + 1)
  have : (k + 4 - 1).factorial = (k + 3) * ((k + 2) * (k + 1).factorial) := rfl
  have : (k + 3) * ((k + 2) * 1) ≤ (k + 3) * ((k + 2) * (k + 1).factorial) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)
  nlinarith
theorem gamma_up {n : ℕ} (h : 4 ≤ n) : Gamma n = ((n - 1).factorial : ℕ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]; exact_mod_cast Gamma_nat_eq_factorial k

/-! ### The inverse functions, for which each orbit ends -/

section
variable {f : ℝ → ℝ → Prop}
/-- For a function that is odd, the negative numbers do as the positive ones. -/
theorem ends_neg (odd : ∀ a x, f a x ↔ f (-a) (-x)) {a : ℝ} : Ends f a → Ends f (-a) := fun ⟨m, h⟩ => by
  have p : ∀ n v, PartialUnary.Power f (-a) n v ↔ PartialUnary.Power f a n (-v) := fun n => by
    induction n with
    | zero => exact fun v => (neg_eq_iff_eq_neg (a := v) (b := a)).symm
    | succ n ih => exact fun v => ⟨fun ⟨y, h, k⟩ => ⟨-y, (ih y).mp h, (odd _ _).mp k⟩,
        fun ⟨y, h, k⟩ => ⟨-y, (ih _).mpr (by rwa [neg_neg]), (odd _ _).mpr (by rwa [neg_neg])⟩⟩
  exact ⟨m, fun v => by rw [p, p]; exact h _⟩
/-- g undoes f, and x − g(x) increases: each step is at least as long as the first one. -/
theorem ends_outside (w : PartialUnary.WellDefined f) (odd : ∀ a x, f a x ↔ f (-a) (-x)) (zero : f 0 0) {g : ℝ → ℝ}
    (m : Monotone fun x => x - g x) (lt : ∀ x, 0 < x → g x < x) (h : ∀ a x, f a x → a = g x ∧ a ≤ 1 ∧ (0 < a → 0 < x)) :
    PartialUnary.EventuallyPeriodic f := periodic <| by
  have pos (a : ℝ) (a0 : 0 < a) : Ends f a := by
    refine ends_from w fun b hb => ?_
    have b0 := (h a b hb).2.2 a0
    refine drops w (fun x => b ≤ x) (fun x => 2 - x) (sub_pos.mpr (lt b b0)) (fun y x hy k => ?_) b le_rfl
    obtain ⟨e, y1, p⟩ := h y x k
    have x0 := p (b0.trans_le hy)
    have l := lt x x0
    have bx : b ≤ x := by linarith
    have s : b - g b ≤ x - g x := m bx
    exact ⟨bx, by linarith, by linarith⟩
  intro a
  rcases lt_trichotomy a 0 with l | rfl | l
  · have := ends_neg odd (pos (-a) (neg_pos.mpr l)); rwa [neg_neg] at this
  · exact ends_same w zero
  · exact pos a l
end

theorem sin_slope : Monotone fun x => x - sin x :=
  monotone_of_deriv_nonneg (differentiable_id.sub differentiable_sin) fun x => by
    have d : HasDerivAt (fun x => x - sin x) (1 - cos x) x := (hasDerivAt_id' x).sub (hasDerivAt_sin x)
    rw [d.deriv]; linarith [cos_le_one x]
theorem tanh_slope : Monotone fun x => x - tanh x := by
  have d (x : ℝ) : HasDerivAt (fun x => x - tanh x) (1 - 1 / cosh x ^ 2) x := by
    have c := (cosh_pos x).ne'
    have := (hasDerivAt_id' x).sub ((hasDerivAt_sinh x).div (hasDerivAt_cosh x) c)
    have e : tanh = sinh / cosh := funext fun x => Hyperbolic.tanh_eq x
    rw [show (fun x => x - tanh x) = (fun x => x) - sinh / cosh by rw [← e]; rfl]
    convert this using 1
    rw [← sq, ← sq, cosh_sq_sub_sinh_sq]
  refine monotone_of_deriv_nonneg (fun x => (d x).differentiableAt) fun x => ?_
  rw [(d x).deriv, sub_nonneg, div_le_one (by have := cosh_pos x; positivity)]
  nlinarith [one_le_cosh x]
theorem arcsin_ends : PartialUnary.EventuallyPeriodic (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ arcsin a = b : ℝ → ℝ → Prop) :=
  ends_outside (wellDefined (D := fun a => -1 ≤ a ∧ a ≤ 1) (g := arcsin))
    (fun a x => and_congr ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩, fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
      (by rw [arcsin_neg, neg_inj])) ⟨by norm_num, arcsin_zero⟩ sin_slope (fun _ => sin_lt)
    fun a x ⟨⟨h, k⟩, e⟩ => ⟨by rw [← e, sin_arcsin h k], k, fun p => e ▸ arcsin_pos.mpr p⟩
theorem artanh_ends : PartialUnary.EventuallyPeriodic (fun a b => (-1 < a ∧ a < 1) ∧ artanh a = b : ℝ → ℝ → Prop) :=
  have pos {x : ℝ} (h : 0 < x) : tanh x < x := by
    have := tanh_slope h.le; simp only [tanh_zero, sub_zero] at this
    exact lt_of_le_of_ne (by linarith) (Hyperbolic.tanh_ne h.ne')
  have odd {a : ℝ} (h : -1 < a ∧ a < 1) : artanh (-a) = -artanh a := by
    have e : -a = tanh (-artanh a) := by rw [tanh_neg, tanh_artanh h]
    rw [e, artanh_tanh]
  ends_outside (wellDefined (D := fun a => -1 < a ∧ a < 1) (g := artanh))
    (fun a x => ⟨fun ⟨h, e⟩ => ⟨⟨by linarith [h.2], by linarith [h.1]⟩, by rw [odd h, e]⟩,
      fun ⟨h, e⟩ => by
        have h : -1 < a ∧ a < 1 := ⟨by linarith [h.2], by linarith [h.1]⟩
        rw [odd h, neg_inj] at e; exact ⟨h, e⟩⟩)
    ⟨by norm_num, artanh_zero⟩ tanh_slope (fun _ => pos)
    fun a x ⟨h, e⟩ => ⟨by rw [← e, tanh_artanh h], h.2.le, fun p => by
      by_contra n
      have l : x ≤ 0 := not_lt.mp n
      have := Hyperbolic.tanh_strictMono.monotone l
      rw [← e, tanh_artanh h, tanh_zero] at this; linarith⟩
/-- cosh(x) ≥ 1 + x²/2 ≥ x + 1/2. -/
theorem arcosh_ends : PartialUnary.EventuallyPeriodic (fun a b => 1 ≤ a ∧ arcosh a = b : ℝ → ℝ → Prop) :=
  periodic fun a => drops (wellDefined (D := fun a => 1 ≤ a) (g := arcosh)) (fun _ => True) id one_half_pos
    (fun a x _ ⟨h, e⟩ => ⟨trivial, by show 0 < a; linarith, by
      have := FixedPoints.cosh_ge (arcosh_nonneg h)
      rw [cosh_arcosh h, e] at this; show x ≤ a - 1 / 2; nlinarith [sq_nonneg (x - 1)]⟩) a trivial
/-- log_b(x) ≤ x − 1/2, for b = 2 or b = 10 or b = e. -/
theorem log_drop {L x y : ℝ} (L1 : 0.69 < L) (L2 : L < 2.32) (h : 0 < x) (e : log x = y * L) : y ≤ x - 1 / 2 := by
  have L0 : 0 < L := by linarith
  have a := log_le_sub_one_of_pos (mul_pos L0 h)
  rw [log_mul L0.ne' h.ne', e] at a
  have b := one_sub_inv_le_log_of_pos L0
  have c : L⁻¹ ≤ 2 - L / 2 := by rw [inv_le_iff_one_le_mul₀ L0]; nlinarith
  by_contra n
  have n : x - 1 / 2 < y := not_le.mp n
  nlinarith
theorem log_ends {f : ℝ → ℝ → Prop} (w : PartialUnary.WellDefined f) {L : ℝ} (L1 : 0.69 < L) (L2 : L < 2.32)
    (h : ∀ x y, f x y → 0 < x ∧ log x = y * L) : PartialUnary.EventuallyPeriodic f :=
  periodic fun a => drops w (fun _ => True) id one_half_pos (fun x y _ k => ⟨trivial, (h x y k).1, log_drop L1 L2 (h x y k).1 (h x y k).2⟩) a trivial
theorem log_two_range : 0.69 < log 2 ∧ log 2 < 2.32 := ⟨by linarith [log_two_gt_d9], by linarith [log_two_lt_d9]⟩
theorem log_ten_range : 0.69 < log 10 ∧ log 10 < 2.32 := by
  obtain ⟨c, e, a, b⟩ := ComplexLogarithms.ten.real
  have : log 10 = c := by
    have := Complex.ofReal_log (show (0 : ℝ) ≤ 10 by norm_num)
    push_cast at this; rw [e] at this; exact_mod_cast this
  exact this ▸ ⟨a, b⟩
/-- In a part of ℝ. -/
theorem log_ends_part {S : Type*} (i : S → ℝ) {f : S → S → Prop} (w : PartialUnary.WellDefined f) {L : ℝ} (L1 : 0.69 < L) (L2 : L < 2.32)
    (h : ∀ x y, f x y → 0 < i x ∧ log (i x) = i y * L) : PartialUnary.EventuallyPeriodic f :=
  periodic fun a => drops w (fun _ => True) i one_half_pos (fun x y _ k => ⟨trivial, (h x y k).1, log_drop L1 L2 (h x y k).1 (h x y k).2⟩) a trivial

/-- A slope that is not as steep as q. -/
private theorem slope {g g' : ℝ → ℝ} {D : Set ℝ} (c : Convex ℝ D) {q : ℝ} (d : ∀ x ∈ D, HasDerivAt g (g' x) x) (b : ∀ x ∈ D, |g' x| ≤ q)
    {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) : |g x - g y| ≤ q * |x - y| :=
  c.norm_image_sub_le_of_norm_hasDerivWithin_le (fun x h => (d x h).hasDerivWithinAt) b hy hx
theorem arccos_ends : PartialUnary.EventuallyPeriodic (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ arccos a = b : ℝ → ℝ → Prop) := periodic fun a => by
  have w := wellDefined (D := fun a : ℝ => -1 ≤ a ∧ a ≤ 1) (g := arccos)
  obtain ⟨d, hd, _⟩ := FixedPoints.cos_unique
  have hd : cos d = d := hd
  have d1 : d ≤ 1 := hd ▸ cos_le_one d
  have d0 : 0 ≤ d := by
    have : -1 ≤ d := hd ▸ neg_one_le_cos d
    rw [← hd]; exact cos_nonneg_of_mem_Icc ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
  rcases lt_or_ge a 0 with l | l
  · refine ends_from w fun x ⟨_, e⟩ => ends_none fun y ⟨⟨_, k⟩, _⟩ => ?_
    have := pi_div_two_lt_arccos.mpr l; rw [e] at this; linarith [pi_gt_three]
  by_cases a1 : a ≤ 1
  · refine leaves w (fun x => 0 ≤ x ∧ x ≤ 1) (d := d) (q := sin 1) (B := 1) ⟨⟨by linarith, d1⟩, ?_⟩ (sin_nonneg_of_nonneg_of_le_pi zero_le_one (by linarith [pi_gt_three]))
      (sin_lt one_pos) (fun x h => abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩) ?_ ⟨l, a1⟩ fun a x y _ h k => ⟨h.2 ▸ arccos_nonneg a, k.1.2⟩
    · conv_lhs => rw [← hd]
      exact arccos_cos d0 (by linarith [pi_gt_three])
    · rintro a x ⟨h, rfl⟩ _ hx
      conv_lhs => rw [← hd, ← cos_arccos h.1 h.2]
      refine slope (convex_Icc 0 1) (g := cos) (g' := fun x => -sin x) (fun x _ => hasDerivAt_cos x) (fun x h => ?_) hx ⟨d0, d1⟩
      rw [abs_neg, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2, pi_gt_three]))]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_gt_three, h.1]) (by linarith [pi_gt_three]) h.2
  · exact ends_none fun x h => a1 h.1.2
private theorem cos_one : cos 1 ≤ 5 / 9 := cos_one_le
theorem arcsec_ends : PartialUnary.EventuallyPeriodic (fun a b => 1 ≤ |a| ∧ arccos a⁻¹ = b : ℝ → ℝ → Prop) := periodic fun a => by
  have w := wellDefined (D := fun a : ℝ => 1 ≤ |a|) (g := fun a => arccos a⁻¹)
  have p := pi_gt_three
  refine ends_from w fun b ⟨_, hb⟩ => ends_from w fun c ⟨b1, hc⟩ => ends_from w fun d ⟨c1, hd⟩ => ends_none fun x ⟨d1, _⟩ => ?_
  have b0 : 0 ≤ b := hb ▸ arccos_nonneg _
  have c0 : 0 ≤ c := hc ▸ arccos_nonneg _
  have d0 : 0 ≤ d := hd ▸ arccos_nonneg _
  rw [abs_of_nonneg b0] at b1; rw [abs_of_nonneg c0] at c1; rw [abs_of_nonneg d0] at d1
  -- c is at most π/2, so that 1/c is more than cos(1), and d is less than 1
  have c2 : c ≤ π / 2 := hc ▸ arccos_le_pi_div_two.mpr (by positivity)
  have i : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ c1
  have j : 5 / 9 < c⁻¹ := by rw [lt_inv_comm₀ (by norm_num) (by linarith)]; norm_num; linarith [pi_lt_d2]
  have k : cos d = c⁻¹ := by rw [← hd, cos_arccos (by linarith) i]
  have : cos d ≤ cos 1 := cos_le_cos_of_nonneg_of_le_pi zero_le_one (by rw [← hd]; exact arccos_le_pi _) d1
  linarith [cos_one]
theorem arccsc_ends : PartialUnary.EventuallyPeriodic (fun a b => 1 ≤ |a| ∧ arcsin a⁻¹ = b : ℝ → ℝ → Prop) := by
  have w := wellDefined (D := fun a : ℝ => 1 ≤ |a|) (g := fun a => arcsin a⁻¹)
  have p := pi_gt_three
  have q := pi_lt_d2
  have odd (a x : ℝ) : (1 ≤ |a| ∧ arcsin a⁻¹ = x) ↔ (1 ≤ |-a| ∧ arcsin (-a)⁻¹ = -x) := by
    rw [abs_neg, inv_neg, arcsin_neg, neg_inj]
  -- 1/sin has a fixed point between 1 and π/2
  have c : ContinuousOn (fun x => x * sin x) (Set.Icc 1 (π / 2)) := by fun_prop
  obtain ⟨d, hd, e⟩ := intermediate_value_Icc (by linarith) c
    (show (1 : ℝ) ∈ Set.Icc _ _ from ⟨by simp [sin_le_one], by simp; linarith⟩)
  have e : d * sin d = 1 := e
  have sd : sin d = d⁻¹ := eq_inv_of_mul_eq_one_right e
  have sp {x : ℝ} (h : x ∈ Set.Icc 1 (π / 2)) : 56 / 81 ≤ sin x ^ 2 ∧ 0 < sin x ∧ 0 ≤ cos x ∧ cos x ≤ 5 / 9 := by
    have s := sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2] : x < π)
    have k := cos_nonneg_of_mem_Icc (x := x) ⟨by linarith [h.1], h.2⟩
    have l : cos x ≤ 5 / 9 := (cos_le_cos_of_nonneg_of_le_pi zero_le_one (by linarith [h.2]) h.1).trans cos_one
    exact ⟨by nlinarith [sin_sq_add_cos_sq x], s, k, l⟩
  have inside (x : ℝ) (hx : x ∈ Set.Icc 1 (π / 2)) : Ends (fun a b => 1 ≤ |a| ∧ arcsin a⁻¹ = b) x := by
    refine leaves w (fun x => x ∈ Set.Icc 1 (π / 2)) (d := d) (q := 9 / 10) (B := 1) ⟨by show 1 ≤ |d|; rw [abs_of_pos (by linarith [hd.1])]; exact hd.1, ?_⟩ (by norm_num) (by norm_num)
      (fun x h => abs_le.mpr ⟨by linarith [h.1, hd.2], by linarith [h.2, hd.1]⟩) ?_ hx ?_
    · show arcsin d⁻¹ = d
      rw [← sd]; exact arcsin_sin (by linarith [hd.1]) hd.2
    · rintro a x ⟨h, k⟩ ha hx
      have sx : sin x = a⁻¹ := by
        have : 0 < a⁻¹ := inv_pos.mpr (by linarith [ha.1])
        rw [← k, sin_arcsin (by linarith) (inv_le_one_of_one_le₀ ha.1)]
      have ea : a = (sin x)⁻¹ := by rw [sx, inv_inv]
      have ed : d = (sin d)⁻¹ := by rw [sd, inv_inv]
      conv_lhs => rw [ea, ed]
      refine slope (convex_Icc 1 (π / 2)) (g := fun x => (sin x)⁻¹) (g' := fun x => -cos x / sin x ^ 2)
        (fun x h => (hasDerivAt_sin x).inv (sp h).2.1.ne') (fun x h => ?_) hx hd
      obtain ⟨a, b, c, d⟩ := sp h
      rw [abs_div, abs_neg, abs_of_nonneg c, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]; linarith
    · rintro a x y ha ⟨_, h⟩ ⟨k, _⟩
      have x0 : 0 ≤ x := h ▸ arcsin_nonneg.mpr (inv_nonneg.mpr (by linarith [ha.1]))
      rw [abs_of_nonneg x0] at k
      exact ⟨k, h ▸ arcsin_le_pi_div_two _⟩
  have pos (a : ℝ) (h : 0 ≤ a) : Ends (fun a b => 1 ≤ |a| ∧ arcsin a⁻¹ = b) a := by
    refine ends_from w fun x ⟨_, h⟩ => ?_
    have x0 : 0 ≤ x := h ▸ arcsin_nonneg.mpr (inv_nonneg.mpr (by assumption))
    by_cases x1 : 1 ≤ x
    · exact inside x ⟨x1, h ▸ arcsin_le_pi_div_two _⟩
    · exact ends_none fun y ⟨k, _⟩ => x1 (by rwa [abs_of_nonneg x0] at k)
  refine periodic fun a => ?_
  rcases le_total 0 a with l | l
  · exact pos a l
  · have := ends_neg odd (pos (-a) (neg_nonneg.mpr l)); rwa [neg_neg] at this

/-! ### Cantor's staircase: from each number between 0 and 1, one reaches the long step at 1/2 -/

section
open Cantor
private abbrev Reach (x : ℝ) : Prop := ∃ m, Unary.power cantor x m = 1 / 2
private theorem reach_next {x : ℝ} : Reach (cantor x) → Reach x := fun ⟨m, h⟩ => ⟨m + 1, by
  have : ∀ m, Unary.power cantor x (m + 1) = Unary.power cantor (cantor x) m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg cantor ih
  rw [this]; exact h⟩
private theorem two_thirds : cantor (2 / 3) = 1 / 2 := by rw [copy_left le_rfl, right (by norm_num)]
private theorem middle {x : ℝ} (h : 1 / 3 ≤ x) (k : x ≤ 2 / 3) : Reach x :=
  ⟨1, le_antisymm (two_thirds ▸ mono k) (third ▸ mono h)⟩
private theorem low (n : ℕ) : ∀ x, (1 / 3) ^ (n + 1) ≤ x → x ≤ 1 / 3 → Reach x := by
  induction n with
  | zero => exact fun x h k => middle (by simpa using h) (by linarith)
  | succ n ih =>
    intro x h k
    have a : (1 / 2) ^ (n + 1 + 1) ≤ cantor x := power (n + 1 + 1) ▸ mono h
    have b : cantor x ≤ 1 / 2 := third ▸ mono k
    refine reach_next ?_
    rcases le_total (1 / 3) (cantor x) with l | l
    · exact middle l (by linarith)
    · rcases Nat.eq_zero_or_pos n with rfl | n0
      · refine reach_next (middle ?_ ?_)
        · rw [← quarter]; exact mono (by norm_num at a ⊢; exact a)
        · exact (mono l).trans (by rw [third]; norm_num)
      · refine ih _ (le_trans ?_ a) l
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have : (1 / 3 : ℝ) ^ m ≤ (1 / 2) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
        calc ((1 : ℝ) / 3) ^ (m + 1 + 1) = (1 / 3) ^ m * (1 / 9) := by ring
          _ ≤ (1 / 2) ^ m * (1 / 8) := mul_le_mul this (by norm_num) (by norm_num) (by positivity)
          _ = (1 / 2) ^ (m + 1 + 1 + 1) := by ring
private theorem top (n : ℕ) : ∀ x, 1 / 3 ≤ x → x ≤ 1 - (1 / 3) ^ (n + 1) → cantor x ≤ 1 - (1 / 2) ^ (n + 1) := by
  induction n with
  | zero => intro x _ h; have := mono (show x ≤ 2 / 3 by norm_num at h; linarith); rw [two_thirds] at this; norm_num; linarith
  | succ n ih =>
    intro x l h
    rw [copy_right l]
    have p : ((1 : ℝ) / 2) ^ (n + 1 + 1) = (1 / 2) ^ (n + 1) / 2 := by ring
    have q : ((1 : ℝ) / 3) ^ (n + 1 + 1) = (1 / 3) ^ (n + 1) / 3 := by ring
    rw [p]; rw [q] at h
    rcases le_total (1 / 3) (3 * x - 2) with k | k
    · have := ih (3 * x - 2) k (by linarith); linarith
    · have := mono k; rw [third] at this
      have : ((1 : ℝ) / 2) ^ (n + 1) ≤ 1 / 2 := by rw [pow_succ]; have := pow_le_one₀ (n := n) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num); linarith
      linarith
private theorem high (n : ℕ) : ∀ x, 2 / 3 ≤ x → x ≤ 1 - (1 / 3) ^ (n + 1) → Reach x := by
  induction n with
  | zero => exact fun x h k => middle (by linarith) (by norm_num at k; linarith)
  | succ n ih =>
    intro x h k
    have a := top _ x (by linarith) k
    have b : 1 / 2 ≤ cantor x := two_thirds ▸ mono h
    refine reach_next ?_
    rcases le_total (cantor x) (2 / 3) with l | l
    · exact middle (by linarith) l
    · rcases Nat.eq_zero_or_pos n with rfl | n0
      · refine reach_next (middle ((show (1 : ℝ) / 3 ≤ 1 / 2 by norm_num).trans (two_thirds ▸ mono l)) ?_)
        have t : cantor (3 / 4) = 2 / 3 := by
          rw [copy_right (by norm_num), show (3 : ℝ) * (3 / 4) - 2 = 1 / 4 by norm_num, quarter]; norm_num
        rw [← t]; exact mono (by norm_num at a ⊢; exact a)
      · refine ih _ l (a.trans (sub_le_sub_left ?_ 1))
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have : (1 / 3 : ℝ) ^ m ≤ (1 / 2) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
        calc ((1 : ℝ) / 3) ^ (m + 1 + 1) = (1 / 3) ^ m * (1 / 9) := by ring
          _ ≤ (1 / 2) ^ m * (1 / 8) := mul_le_mul this (by norm_num) (by norm_num) (by positivity)
          _ = (1 / 2) ^ (m + 1 + 1 + 1) := by ring
theorem cantor_ends : Unary.EventuallyPeriodic cantor := fun x => by
  rcases le_or_gt x 0 with l | x0
  · exact ⟨1, 0, show cantor (cantor x) = cantor x by rw [left l, zero]⟩
  rcases le_or_gt 1 x with l | x1
  · exact ⟨1, 0, show cantor (cantor x) = cantor x by rw [right l, one]⟩
  have tiny {y : ℝ} (h : 0 < y) : ∃ n : ℕ, (1 / 3 : ℝ) ^ (n + 1) ≤ y := by
    obtain ⟨n, k⟩ := exists_pow_lt_of_lt_one h (show (1 : ℝ) / 3 < 1 by norm_num)
    exact ⟨n, (pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ).trans k.le⟩
  have r : Reach x := by
    rcases le_total x (1 / 3) with l | l
    · obtain ⟨n, h⟩ := tiny x0; exact low n x h l
    rcases le_total x (2 / 3) with k | k
    · exact middle l k
    · obtain ⟨n, h⟩ := tiny (sub_pos.mpr x1); exact high n x k (by linarith)
  obtain ⟨m, h⟩ := r
  exact ⟨m, 0, show cantor (Unary.power cantor x m) = _ by rw [h, half]⟩
end

/-! ### Roots: only 0 and 1 stay, and the others come to an end, or never -/

private theorem num_lt {k n : ℕ} (k2 : 2 ≤ k) (h : 2 ≤ n) : n < n ^ k := by
  calc n = n ^ 1 := (pow_one n).symm
    _ < n ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
theorem nat_roots {f : ℕ → ℕ → Prop} (w : PartialUnary.WellDefined f) {k : ℕ} (k2 : 2 ≤ k) (h : ∀ a b, f a b → b ^ k = a) :
    PartialUnary.EventuallyPeriodic f := periodic fun a => falls w (fun _ => True) id (fun a x _ e => by
  obtain rfl := h a x e
  rcases Nat.lt_or_ge x 2 with l | l
  · left
    have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl
    · rw [zero_pow (by omega)]
    · rw [one_pow]
  · exact .inr ⟨trivial, num_lt k2 l⟩) a trivial
theorem int_roots {f : ℤ → ℤ → Prop} (w : PartialUnary.WellDefined f) {k : ℕ} (k2 : 2 ≤ k) (h : ∀ a b, f a b → b ^ k = a ∧ (b = -1 → a = -1)) :
    PartialUnary.EventuallyPeriodic f := periodic fun a => falls w (fun _ => True) Int.natAbs (fun a x _ e => by
  obtain ⟨rfl, m⟩ := h a x e
  rcases Nat.lt_or_ge x.natAbs 2 with l | l
  · left
    have : x = 0 ∨ x = 1 ∨ x = -1 := by omega
    rcases this with rfl | rfl | rfl
    · rw [zero_pow (by omega)]
    · rw [one_pow]
    · exact (m rfl).symm
  · exact .inr ⟨trivial, by rw [Int.natAbs_pow]; exact num_lt k2 l⟩) a trivial
theorem rat_roots {f : ℚ → ℚ → Prop} (w : PartialUnary.WellDefined f) {k : ℕ} (k2 : 2 ≤ k) (h : ∀ a b, f a b → b ^ k = a ∧ (b = -1 → a = -1)) :
    PartialUnary.EventuallyPeriodic f := periodic fun a => falls w (fun _ => True) (fun q => q.num.natAbs + q.den) (fun a x _ e => by
  obtain ⟨rfl, m⟩ := h a x e
  have le (n : ℕ) : n ≤ n ^ k := by
    rcases Nat.eq_zero_or_pos n with rfl | p
    · exact Nat.zero_le _
    · exact Nat.le_self_pow (by omega) n
  have num := le x.num.natAbs; have den := le x.den
  rcases Nat.lt_or_ge x.den 2 with d | d
  · rcases Nat.lt_or_ge x.num.natAbs 2 with l | l
    · left
      have d1 : x.den = 1 := by have := x.pos; omega
      have e : x = x.num := (Rat.coe_int_num_of_den_eq_one d1).symm
      have : x.num = 0 ∨ x.num = 1 ∨ x.num = -1 := by omega
      rcases this with i | i | i <;> rw [i] at e <;> push_cast at e
      · rw [e, zero_pow (by omega)]
      · rw [e, one_pow]
      · rw [m e]; exact e
    · right; have := num_lt k2 l; rw [Rat.num_pow, Rat.den_pow, Int.natAbs_pow]; exact ⟨trivial, by omega⟩
  · right; have := num_lt k2 d; rw [Rat.num_pow, Rat.den_pow, Int.natAbs_pow]; exact ⟨trivial, by omega⟩) a trivial

/-- x, the square root of x, the square root of that… for x > 1. -/
theorem root_down {n : ℕ} (n2 : 2 ≤ n) : ∃ x : ℕ → ℝ, (∀ k, 1 < x k ∧ x k = x (k + 1) ^ n) ∧ Function.Injective x := by
  have n0 : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  obtain ⟨x, _, h⟩ := orbit (f := fun x y : ℝ => 1 < y ∧ x = y ^ n ∧ y < x) (fun x => 1 < x) one_lt_two fun x hx => by
    have y1 : 1 < x ^ (n : ℝ)⁻¹ := one_lt_rpow hx n0
    have e : x = (x ^ (n : ℝ)⁻¹) ^ n := (rpow_inv_natCast_pow (by linarith) (by omega)).symm
    refine ⟨x ^ (n : ℝ)⁻¹, ⟨y1, e, ?_⟩, y1⟩
    conv_rhs => rw [e]
    exact lt_self_pow₀ y1 (by omega)
  have m : StrictAnti x := strictAnti_nat_of_succ_lt fun k => (h k).2.2.2
  exact ⟨x, fun k => ⟨(h k).1, (h k).2.2.1⟩, m.injective⟩

end Odbas.Orbits
