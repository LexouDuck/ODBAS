import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Odbas.FarAway

/-! Roots, powers of 2 and logarithms on ℚ, where they are only defined for some numbers. -/

namespace Odbas.FarAway
open Filter Topology PartialUnary

theorem root_small {a x : ℚ} {k : ℕ} (k0 : k ≠ 0) (e : x ^ k = a) : dist x 0 ≤ dist a 0 + 1 := by
  rw [Rat.dist_eq, Rat.dist_eq, ← e]; push_cast; rw [sub_zero, sub_zero, abs_pow]
  rcases le_total |(x : ℝ)| 1 with h | h
  · have := pow_nonneg (abs_nonneg (x : ℝ)) k; linarith
  · have := le_self_pow₀ h k0; linarith
/-- Nothing below 0. -/
theorem negative {g : ℚ → ℚ → Prop} (h : ∀ a x, g a x → 0 ≤ a) : ∀ᶠ a in atBot, ∀ x, ¬ g a x :=
  (eventually_lt_atBot 0).mono fun a k x e => (h a x e).not_gt k

/-! ### 2ˣ, for whole numbers -/

local notation "E" => (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop)

theorem exp2_bounded : ¬ VerticallyAsymptotic E := locally_bounded fun a => ⟨0, (2 : ℝ) ^ ((a : ℝ) + 1), (eventually_lt_nhds (show a < a + 1 by linarith)).mono
  fun b h x e => by
    rw [Rat.dist_eq, ← e, Rat.cast_zero, sub_zero, abs_of_pos (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast h.le)⟩
theorem exp2_whole (n : ℕ) : E n (2 ^ n) := by push_cast; exact Real.rpow_natCast 2 n
theorem exp2_whole_neg (n : ℕ) : E (-n) (2 ^ n)⁻¹ := by
  push_cast; rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
theorem exp2_settles : HorizontallyAsymptotic E := by
  refine ⟨0, _, Set.mem_insert_of_mem _ rfl, ?_, fun u h => ?_⟩
  · exact (down (S := ℚ) (u := fun n => -n) fun n => le_rfl).frequently (.of_forall fun n => ⟨_, exp2_whole_neg n⟩)
  · obtain ⟨ε, p, b⟩ := Metric.mem_nhds_iff.mp h
    have t : Tendsto (fun a : ℚ => (2 : ℝ) ^ (a : ℝ)) atBot (𝓝 0) :=
      (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp (tendsto_ratCast_atBot_iff.mpr tendsto_id)
    refine (t.eventually_lt_const p).mono fun a l x e => b (Metric.mem_ball.mpr ?_)
    rw [Rat.dist_eq, ← e, Rat.cast_zero, sub_zero, abs_of_pos (by positivity)]; exact l
theorem exp2_slant : ¬ ObliquelyAsymptotic E := not_oblique_rat
  (fast_on rat rat_top (fun n => (2 * n : ℕ)) (fun n => 2 ^ (2 * n)) (up fun n => by exact_mod_cast Nat.le_mul_of_pos_left n two_pos) (fun n => exp2_whole _) fun n => by
    simp only [Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, norm_pow, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast exp2_big n)
  (slow_on rat rat_bot (fun n => -n) (fun n => (2 ^ n)⁻¹) (down fun n => le_rfl) exp2_whole_neg fun n => by
    simp only [Rat.cast_neg, Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, norm_neg, norm_inv, norm_pow, Real.norm_natCast, Real.norm_ofNat]
    exact mul_le_of_le_one_right n.cast_nonneg (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))))

/-! ### Logarithms, for the powers of some number -/

section
variable {b : ℝ} {q : ℕ} (e : (q : ℝ) = b) (h : 2 ≤ q)
include e h
theorem log_whole (n : ℕ) : (fun a x => b ^ (x : ℝ) = a : ℚ → ℚ → Prop) (q ^ n) n := by
  subst e; push_cast; exact Real.rpow_natCast _ n
theorem log_falls : VerticallyAsymptotic (fun a x => b ^ (x : ℝ) = a : ℚ → ℚ → Prop) := by
  have b1 : 1 < b := by rw [← e]; exact_mod_cast h
  have q1 : (1 : ℚ) < q := by exact_mod_cast h
  refine ⟨0, _, Set.mem_insert_of_mem _ rfl, atBot, Set.mem_insert_of_mem _ rfl, ?_, fun u k => ?_⟩
  · have t : Tendsto (fun n : ℕ => ((q : ℚ) ^ n)⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_pow_atTop_atTop_of_one_lt q1)
    refine t.frequently (.of_forall fun n => ⟨-n, ?_⟩)
    push_cast; rw [Real.rpow_neg (by linarith), Real.rpow_natCast, e]
  · obtain ⟨m, k⟩ := mem_atBot_sets.mp k
    obtain ⟨r, r0, l⟩ := exists_rat_btwn (show (0 : ℝ) < b ^ (m : ℝ) by positivity)
    refine mem_of_superset (Ioo_mem_nhdsGT (show (0 : ℚ) < r by exact_mod_cast r0)) fun a i x s => k x ?_
    have : b ^ (x : ℝ) < b ^ (m : ℝ) := by rw [s]; exact lt_trans (by exact_mod_cast i.2) l
    exact_mod_cast ((Real.rpow_lt_rpow_left_iff b1).mp this).le
theorem log_positive (a x : ℚ) (k : b ^ (x : ℝ) = a) : 0 ≤ a := by
  have : 0 < b := by rw [← e]; exact_mod_cast (by omega : 0 < q)
  exact_mod_cast k ▸ (Real.rpow_pos_of_pos this (x : ℝ)).le
theorem log_up_to (n : ℕ) : (n : ℚ) ≤ (q : ℚ) ^ (2 * n) := by exact_mod_cast (Nat.le_mul_of_pos_left n two_pos).trans (Nat.lt_pow_self h).le
theorem log_climbs : ¬ HorizontallyAsymptotic (fun a x => b ^ (x : ℝ) = a : ℚ → ℚ → Prop) := not_horizontal_rat
  (flees_on rat (fun n => (q : ℚ) ^ (2 * n)) (fun n => (2 * n : ℕ)) (up (log_up_to e h)) (fun n => log_whole e h _) fun n => by
    rw [Rat.cast_natCast, Real.norm_natCast]; exact_mod_cast Nat.le_mul_of_pos_left n two_pos) (nothing (negative (log_positive e h)))
theorem log_slant : ¬ ObliquelyAsymptotic (fun a x => b ^ (x : ℝ) = a : ℚ → ℚ → Prop) := not_oblique_rat
  (slow_on rat rat_top (fun n => (q : ℚ) ^ (2 * n)) (fun n => (2 * n : ℕ)) (up (log_up_to e h)) (fun n => log_whole e h _) fun n => by
    simp only [Rat.cast_pow, Rat.cast_natCast, norm_pow, Real.norm_natCast]; exact_mod_cast (exp2_big n).trans (Nat.pow_le_pow_left h _))
  (nothing_slant (negative (log_positive e h)))
end

end Odbas.FarAway
