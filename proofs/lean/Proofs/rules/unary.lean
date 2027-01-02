import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Odbas.Analysis
import Odbas.FarAway

/-! The rules of `data/rules.toml` for the `unary` kind. -/

namespace rules.unary
open Odbas Odbas.Unary
variable {S : Type u} (f : S → S)

theorem identity_imp_involutive :
    Identity f → Involutive f := by
  grind

theorem identity_imp_idempotent :
    Identity f → Idempotent f := by
  grind

theorem identity_imp_increasing [LE S] :
    Identity f → Increasing f := by
  grind

theorem identity_imp_strictly_increasing [LT S] :
    Identity f → StrictlyIncreasing f := by
  grind

theorem idempotent_imp_potent :
    Idempotent f → Potent f := fun h a => ⟨0, h a⟩

theorem involutive_imp_potent :
    Involutive f → Potent f := fun h a => ⟨1, congrArg f (h a)⟩

theorem involutive_imp_bijective :
    Involutive f → Bijective f := by
  intro h
  exact ⟨fun a b n e => n (by rw [← h a, ← h b, e]), fun a => ⟨f a, h a⟩⟩

theorem constant_imp_idempotent :
    Constant f → Idempotent f := by
  grind

theorem constant_imp_unipotent :
    Constant f → Unipotent f := by
  grind

theorem injective_and_idempotent_imp_identity :
    Injective f → Idempotent f → Identity f := by
  intro h i a
  exact Classical.byContradiction fun n => h _ _ n (i a)

theorem surjective_and_idempotent_imp_identity :
    Surjective f → Idempotent f → Identity f := by
  intro s i a
  have ⟨x, h⟩ := s a
  rw [← h, i x]

theorem has_fixed_point_imp_not_anti_identity :
    HasFixedPoint f → ¬ AntiIdentity f := by
  grind

theorem strictly_increasing_imp_injective [LinearOrder S] :
    StrictlyIncreasing f → Injective f := fun h a b n e =>
  (lt_or_gt_of_ne n).elim (fun l => (h a b l).ne e) (fun l => (h b a l).ne e.symm)

theorem strictly_decreasing_imp_injective [LinearOrder S] :
    StrictlyDecreasing f → Injective f := fun h a b n e =>
  (lt_or_gt_of_ne n).elim (fun l => (h a b l).ne e.symm) (fun l => (h b a l).ne e)

theorem identity_imp_odd [CommRing S] [IsDomain S] [CharZero S] :
    Identity f → Unary.Odd f := fun h a => by
  rw [h, h]

theorem identity_imp_additive [CommSemiring S] [IsCancelAdd S] [CharZero S] :
    Identity f → Additive f := fun h a b => by
  rw [h, h, h]

theorem identity_imp_multiplicative [CommSemiring S] [IsCancelAdd S] [CharZero S] :
    Identity f → Multiplicative f := fun h a b => by
  rw [h, h, h]

private theorem at_zero [CommSemiring S] [IsCancelAdd S] (h : Additive f) : f 0 = 0 := by
  have := h 0 0; rw [add_zero] at this; exact left_eq_add.mp this

theorem additive_imp_odd [CommRing S] [IsDomain S] [CharZero S] :
    Additive f → Unary.Odd f := fun h a => by
  rw [eq_neg_iff_add_eq_zero, ← h, neg_add_cancel, at_zero f h]

theorem additive_imp_subadditive [CommSemiring S] [IsCancelAdd S] [LinearOrder S]
    [IsStrictOrderedRing S] [ExistsAddOfLE S] [Archimedean S] :
    Additive f → Subadditive f := fun h a b => (h a b).le

theorem odd_and_subadditive_imp_additive [CommRing S] [IsDomain S] [LinearOrder S] [IsStrictOrderedRing S]
    [ExistsAddOfLE S] [Archimedean S] :
    Unary.Odd f → Subadditive f → Additive f := fun o h a b => by
  refine le_antisymm (h a b) ?_
  have := h (-a) (-b)
  rw [← neg_add, o, o, o] at this
  linarith

theorem additive_imp_has_fixed_point [CommSemiring S] [IsCancelAdd S] [CharZero S] :
    Additive f → HasFixedPoint f := fun h => ⟨0, at_zero f h⟩

theorem odd_imp_has_fixed_point [CommRing S] [IsDomain S] [CharZero S] :
    Unary.Odd f → HasFixedPoint f := fun h => by
  have h := h 0
  rw [neg_zero, eq_neg_iff_add_eq_zero, ← two_mul] at h
  exact ⟨0, (mul_eq_zero.mp h).resolve_left two_ne_zero⟩

theorem injective_imp_not_even [CommRing S] [IsDomain S] [CharZero S] :
    Injective f → ¬ Unary.Even f := fun h e => by
  refine h (-1) 1 (fun n => ?_) (e 1)
  rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two] at n
  exact two_ne_zero n

theorem even_and_odd_imp_constant [CommRing S] [IsDomain S] [CharZero S] :
    Unary.Even f → Unary.Odd f → Constant f := fun e o a b => by
  have zero : ∀ a, f a = 0 := fun a => by
    have h := (e a).symm.trans (o a)
    rw [eq_neg_iff_add_eq_zero, ← two_mul] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  rw [zero, zero]

theorem constant_imp_even [CommRing S] [IsDomain S] [CharZero S] :
    Constant f → Unary.Even f := fun h a => h _ _

theorem constant_imp_periodic [CommSemiring S] [IsCancelAdd S] [CharZero S] :
    Constant f → Periodic f := fun h => ⟨1, one_ne_zero, fun _ => h _ _⟩

theorem injective_imp_not_periodic [CommSemiring S] [IsCancelAdd S] [CharZero S] :
    Injective f → ¬ Periodic f := fun h ⟨p, n, e⟩ =>
  h (0 + p) 0 (by rwa [zero_add]) (e 0)

section
variable [CommSemiring S] [IsCancelAdd S] [LinearOrder S] [IsStrictOrderedRing S] [ExistsAddOfLE S]
  [Archimedean S]

/-- The step can be taken above 0, and as many times as needed. -/
private theorem reach (h : Periodic f) (a c : S) : ∃ d, c ≤ d ∧ f (a + d) = f a := by
  obtain ⟨p, n, e⟩ := h
  have up : ∃ q, 0 < q ∧ ∀ a, f (a + q) = f a := by
    rcases lt_or_gt_of_ne n with l | l
    · obtain ⟨q, hq⟩ := exists_add_of_le l.le
      refine ⟨q, lt_of_le_of_ne ?_ ?_, fun a => ?_⟩
      · by_contra! g; exact absurd hq (add_neg l g).ne'
      · rintro rfl; rw [add_zero] at hq; exact n hq.symm
      · rw [← e (a + q), add_assoc, add_comm q p, ← hq, add_zero]
    · exact ⟨p, l, e⟩
  obtain ⟨q, hq, e⟩ := up
  obtain ⟨k, hk⟩ := Archimedean.arch c hq
  refine ⟨k • q, hk, ?_⟩
  clear hk
  induction k with
  | zero => rw [zero_nsmul, add_zero]
  | succ k ih => rw [succ_nsmul, ← add_assoc, e, ih]

theorem increasing_and_periodic_imp_constant :
    Increasing f → Periodic f → Constant f := fun h p => by
  have le : ∀ a b, a ≤ b → f a = f b := fun a b l => by
    obtain ⟨c, rfl⟩ := exists_add_of_le l
    obtain ⟨d, hd, e⟩ := reach f p a c
    exact le_antisymm (h _ _ l) ((h _ _ (add_le_add_right hd a)).trans e.le)
  exact fun a b => (le_total a b).elim (le a b) fun l => (le b a l).symm

theorem decreasing_and_periodic_imp_constant :
    Decreasing f → Periodic f → Constant f := fun h p => by
  have le : ∀ a b, a ≤ b → f a = f b := fun a b l => by
    obtain ⟨c, rfl⟩ := exists_add_of_le l
    obtain ⟨d, hd, e⟩ := reach f p a c
    exact le_antisymm (e.symm.le.trans (h _ _ (add_le_add_right hd a))) (h _ _ l)
  exact fun a b => (le_total a b).elim (le a b) fun l => (le b a l).symm

end

theorem constant_imp_convex [Field S] [LinearOrder S] [IsStrictOrderedRing S] :
    Constant f → Convex f := fun h a b t _ => by
  rw [h (t * a + (1 - t) * b) 0, h a 0, h b 0]; exact (by ring : f 0 = _).le

theorem identity_imp_convex [Field S] [LinearOrder S] [IsStrictOrderedRing S] :
    Identity f → Convex f := fun h a b t _ => by
  rw [h, h, h]

theorem identity_imp_continuous [TopologicalSpace S] : Identity f → Unary.Continuous f := fun h => by
  rw [show f = id from funext h]; exact continuous_id

section
variable [NontriviallyNormedField S]

theorem constant_imp_analytic : Constant f → Analytic f := fun h a => by
  rw [show f = fun _ => f 0 from funext fun x => h x 0]; exact analyticAt_const

theorem identity_imp_analytic : Identity f → Analytic f := fun h a => by
  rw [show f = fun x => x from funext h]; exact analyticAt_id

theorem analytic_imp_smooth : Analytic f → Smooth f := fun h =>
  AnalyticOnNhd.contDiff fun a _ => h a

theorem smooth_imp_continuously_differentiable :
    Smooth f → ContinuouslyDifferentiable f := fun h => h.of_le (by exact_mod_cast le_top)

theorem continuously_differentiable_imp_differentiable :
    ContinuouslyDifferentiable f → Differentiable f := fun h => h.differentiable one_ne_zero

theorem differentiable_imp_continuous : Differentiable f → Unary.Continuous f := fun h =>
  _root_.Differentiable.continuous h

end

/-! ### Applied again and again -/

theorem has_unique_fixed_point_imp_has_fixed_point : HasUniqueFixedPoint f → HasFixedPoint f := fun ⟨x, h, _⟩ => ⟨x, h⟩
theorem constant_and_has_fixed_point_imp_has_unique_fixed_point :
    Constant f → HasFixedPoint f → HasUniqueFixedPoint f := fun c ⟨x, h⟩ => ⟨x, h, fun y k => by rw [← k, c y x, h]⟩
theorem identity_and_has_unique_fixed_point_imp_constant : Identity f → HasUniqueFixedPoint f → Constant f :=
  fun i ⟨x, _, u⟩ a b => by rw [i, i, u a (i a), u b (i b)]
theorem potent_imp_eventually_periodic : Potent f → EventuallyPeriodic f := fun h a =>
  (h a).elim fun n k => ⟨1, n, by rw [show 1 + (n + 1) = n + 2 by omega]; exact k⟩
theorem unipotent_imp_eventually_periodic : Unipotent f → EventuallyPeriodic f := fun h a => ⟨2, 0, h (f a) a⟩
theorem strictly_increasing_and_eventually_periodic_imp_identity [LinearOrder S] :
    StrictlyIncreasing f → EventuallyPeriodic f → Identity f := fun h p a => by
  -- otherwise it always goes on in the same direction
  have step {R : S → S → Prop} (t : ∀ {a b c}, R a b → R b c → R a c) (m : ∀ a b, R a b → R (f a) (f b))
      (k : R a (f a)) (i n : ℕ) : R (power f a i) (power f a (i + (n + 1))) := by
    have one (i : ℕ) : R (power f a i) (power f a (i + 1)) := by
      induction i with
      | zero => exact k
      | succ i ih => exact m _ _ ih
    induction n with
    | zero => exact one i
    | succ n ih => exact t ih (one _)
  obtain ⟨i, n, e⟩ := p a
  rcases lt_trichotomy a (f a) with k | k | k
  · exact absurd e (step (R := (· < ·)) lt_trans h k i n).ne'
  · exact k.symm
  · exact absurd e (step (R := (· > ·)) (fun p q => lt_trans q p) (fun a b => h b a) k i n).ne

/-! ### Between + and × -/

theorem additive_and_exponential_imp_constant [NonUnitalNonAssocSemiring S] [IsCancelAdd S] :
    Additive f → Exponential f → Constant f := fun h k a b => by
  have zero : f 0 = 0 := by have := h 0 0; rw [add_zero] at this; exact left_eq_add.mp this
  have all (a : S) : f a = 0 := by have := k a 0; rwa [add_zero, zero, mul_zero] at this
  rw [all, all]
theorem logarithmic_imp_constant [NonUnitalNonAssocSemiring S] [IsCancelAdd S] :
    Logarithmic f → Constant f := fun h a b => by
  have all (a : S) : f a = 0 := by have := h a 0; rw [mul_zero] at this; exact right_eq_add.mp this
  rw [all, all]

/-! ### Orders and distances -/

theorem identity_imp_extensive [Preorder S] : Identity f → Extensive f := fun h a => (h a).ge
theorem additive_imp_superadditive [CommSemiring S] [IsCancelAdd S] [LinearOrder S] [IsStrictOrderedRing S]
    [ExistsAddOfLE S] [Archimedean S] : Additive f → Superadditive f := fun h a b => (h a b).ge
theorem identity_imp_superadditive [CommSemiring S] [IsCancelAdd S] [LinearOrder S] [IsStrictOrderedRing S]
    [ExistsAddOfLE S] [Archimedean S] : Identity f → Superadditive f := fun h a b => by rw [h, h, h]
theorem identity_imp_concave [Field S] [LinearOrder S] [IsStrictOrderedRing S] :
    Identity f → Concave f := fun h a b t _ => by rw [h, h, h]
theorem constant_imp_concave [Field S] [LinearOrder S] [IsStrictOrderedRing S] :
    Constant f → Concave f := fun h a b t _ => by rw [h a (t * a + (1 - t) * b), h b (t * a + (1 - t) * b)]; linarith
section
variable [CommSemiring S] [IsCancelAdd S] [LinearOrder S] [IsStrictOrderedRing S] [ExistsAddOfLE S] [Archimedean S]
theorem subadditive_and_superadditive_imp_additive : Subadditive f → Superadditive f → Additive f := fun h k a b =>
  le_antisymm (h a b) (k a b)
end
section
variable [CommRing S] [IsDomain S] [LinearOrder S] [IsStrictOrderedRing S] [ExistsAddOfLE S] [Archimedean S]
theorem odd_and_superadditive_imp_additive : Unary.Odd f → Superadditive f → Additive f := fun o h a b => by
  refine le_antisymm ?_ (h a b)
  have := h (-a) (-b)
  rw [← neg_add, o, o, o] at this
  linarith
theorem odd_and_extensive_imp_identity : Unary.Odd f → Extensive f → Identity f := fun o h a => by
  have := h (-a); rw [o] at this
  exact le_antisymm (neg_le_neg_iff.mp this) (h a)
end
section
variable [Field S] [LinearOrder S] [IsStrictOrderedRing S]
private theorem middle (h : Concave f) (a b : S) : (f a + f b) / 2 ≤ f ((a + b) / 2) := by
  have := h a b (1 / 2) ⟨by positivity, by rw [div_le_one two_pos]; exact one_le_two⟩
  rw [show 1 / 2 * f a + (1 - 1 / 2) * f b = (f a + f b) / 2 by ring, show 1 / 2 * a + (1 - 1 / 2) * b = (a + b) / 2 by ring] at this
  exact this
theorem odd_and_concave_imp_additive : Unary.Odd f → Concave f → Additive f := fun o h => by
  have same (a b : S) : f ((a + b) / 2) = (f a + f b) / 2 := by
    refine le_antisymm ?_ (middle f h a b)
    have := middle f h (-a) (-b)
    rw [show (-a + -b) / 2 = -((a + b) / 2) by ring, o, o, o] at this
    linarith
  have zero : f 0 = 0 := by have := o 0; rw [neg_zero] at this; linarith
  intro a b
  have s := same (a + b) 0
  rw [add_zero, zero, add_zero, same] at s
  linarith
theorem even_and_convex_and_concave_imp_constant : Unary.Even f → Convex f → Concave f → Constant f := fun e v h => by
  have all (a : S) : f a = f 0 := by
    have p := middle f h a (-a)
    have q := v a (-a) (1 / 2) ⟨by positivity, by rw [div_le_one two_pos]; exact one_le_two⟩
    rw [show 1 / 2 * a + (1 - 1 / 2) * -a = 0 by ring, e] at q
    rw [show (a + -a) / 2 = 0 by ring, e] at p
    linarith
  exact fun a b => (all a).trans (all b).symm
/-- Without any bound, a line that goes down somewhere goes down for ever. -/
theorem bounded_and_concave_imp_constant : Unary.Bounded f → Concave f → Constant f := fun ⟨m, n, l⟩ h => by
  have all (a b : S) : ¬ f a < f b := fun d => by
    have p : 0 < f b - m + 1 := by linarith [(l b).1]
    let t := (f b - f a) / (f b - m + 1)
    have t0 : 0 < t := div_pos (by linarith) p
    have t1 : t ≤ 1 := by rw [div_le_one p]; linarith [(l a).1]
    have := h (b + (a - b) / t) b t ⟨t0.le, t1⟩
    rw [show t * (b + (a - b) / t) + (1 - t) * b = a by field_simp; ring] at this
    have low := mul_le_mul_of_nonneg_left (l (b + (a - b) / t)).1 t0.le
    have e : t * (f b - m + 1) = f b - f a := div_mul_cancel₀ _ p.ne'
    nlinarith
  exact fun a b => le_antisymm (not_lt.mp (all b a)) (not_lt.mp (all a b))
theorem bounded_and_convex_imp_constant : Unary.Bounded f → Convex f → Constant f := fun ⟨m, n, l⟩ h => by
  have := bounded_and_concave_imp_constant (fun a => -f a) ⟨-n, -m, fun a => ⟨neg_le_neg (l a).2, neg_le_neg (l a).1⟩⟩ fun a b t i => by
    have := h a b t i
    show t * -f a + (1 - t) * -f b ≤ -f (t * a + (1 - t) * b); linarith
  exact fun a b => neg_injective (this a b)
end
section
variable [MetricSpace S]
theorem identity_imp_isometry : Identity f → Unary.Isometry f := fun h a b => by rw [h, h]
theorem isometry_imp_injective : Unary.Isometry f → Injective f := fun h _ _ n e => n (h.injective e)
theorem isometry_imp_lipschitz : Unary.Isometry f → Lipschitz f := fun h => ⟨1, h.lipschitz⟩
theorem constant_imp_lipschitz : Constant f → Lipschitz f := fun h => ⟨0, fun a b => by simp [h a b]⟩
theorem lipschitz_imp_uniformly_continuous : Lipschitz f → UniformlyContinuous f := fun ⟨_, h⟩ => h.uniformContinuous
theorem uniformly_continuous_imp_continuous : UniformlyContinuous f → Unary.Continuous f := fun h =>
  UniformContinuous.continuous h
end

/-! ### When the element is the only one

For the `only_when` of `data/properties.toml`: when two elements do what the property says of one, they are
the same. -/

theorem injective_imp_only_surjective {S : Type u} {x : S → S} (h : Injective x) :
    ∀ a b c, x b = a → x c = a → b = c := fun _ b c p q =>
  Classical.byContradiction fun n => h b c n (p.trans q.symm)

section
variable [PseudoMetricSpace S] [Directions S]

theorem continuous_imp_not_vertically_asymptotic : Unary.Continuous f → ¬ VerticallyAsymptotic f := FarAway.continuous
theorem constant_imp_horizontally_asymptotic : Constant f → HorizontallyAsymptotic f := fun h => by
  obtain ⟨l, k⟩ := Directions.far_nonempty (S := S)
  obtain ⟨a⟩ := (Directions.far_neBot l k).nonempty
  exact FarAway.settled (f a) k (.of_forall fun b => h b a)
theorem identity_imp_obliquely_asymptotic [Semiring S] [Nontrivial S] : Identity f → ObliquelyAsymptotic f := fun h => by
  obtain ⟨l, k⟩ := Directions.far_nonempty (S := S)
  exact FarAway.line 1 0 one_ne_zero k (.of_forall fun a => by rw [h a, one_mul, add_zero])

end

end rules.unary
