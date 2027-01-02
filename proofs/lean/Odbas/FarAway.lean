import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorial.Basic
import Odbas.Asymptotes
import Odbas.Functions

/-! How to see that a function has an asymptote, or none. -/

namespace Odbas.FarAway
open Filter Topology Bornology PartialUnary

/-! ### How numbers of any kind are seen as real or complex ones -/

/-- `c` puts S in K, and distances, sums and products stay the same. -/
structure Seen {S K : Type*} [PseudoMetricSpace S] [NormedField K] [Zero S] [Add S] [Mul S] (c : S → K) : Prop where
  dist : ∀ a b, dist a b = dist (c a) (c b)
  add : ∀ a b, c (a + b) = c a + c b
  mul : ∀ a b, c (a * b) = c a * c b
  zero : ∀ a, c a = 0 → a = 0

theorem nat : Seen (Nat.cast : ℕ → ℝ) := ⟨fun a b => (Nat.dist_cast_real a b).symm, Nat.cast_add, Nat.cast_mul, fun _ => Nat.cast_eq_zero.mp⟩
theorem int : Seen (Int.cast : ℤ → ℝ) := ⟨fun a b => (Int.dist_cast_real a b).symm, Int.cast_add, Int.cast_mul, fun _ => Int.cast_eq_zero.mp⟩
theorem rat : Seen (Rat.cast : ℚ → ℝ) := ⟨fun a b => (Rat.dist_cast a b).symm, Rat.cast_add, Rat.cast_mul, fun _ => Rat.cast_eq_zero.mp⟩
theorem self {K : Type*} [NormedField K] : Seen (fun a : K => a) := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ h => h⟩

section
variable {S K : Type*} [PseudoMetricSpace S] [Directions S] [NormedField K] {g : S → S → Prop} {l : Filter S}

/-! ### Vertical asymptotes -/

/-- Among whole numbers, nothing is close to a number but itself. -/
theorem discrete [DiscreteTopology S] : ¬ VerticallyAsymptotic g := by
  rintro ⟨a, l, h, m, _, f, _⟩
  have := Directions.near_le a l h
  rw [nhdsWithin, nhds_discrete, ← principal_singleton, inf_principal, Set.inter_compl_self, principal_empty, le_bot_iff] at this
  subst this; exact f trivial
theorem discrete_total [DiscreteTopology S] {f : S → S} : ¬ Unary.VerticallyAsymptotic f := fun h => discrete (vertically_graph.mpr h)

/-- Around each number, the results stay in some ball. -/
theorem locally_bounded (h : ∀ a, ∃ o, ∃ C : ℝ, ∀ᶠ b in 𝓝 a, ∀ x, g b x → dist x o ≤ C) : ¬ VerticallyAsymptotic g := by
  rintro ⟨a, l, k, m, hm, f, t⟩
  obtain ⟨o, C, e⟩ := h a
  have := t _ (Directions.far_le m hm (isCobounded_compl_iff.mpr (Metric.isBounded_closedBall (x := o) (r := C))))
  have e : ∀ᶠ b in l, ∀ x, g b x → dist x o ≤ C := ((Directions.near_le a l k).trans nhdsWithin_le_nhds) e
  obtain ⟨b, ⟨x, hx⟩, hb, hc⟩ := (f.and_eventually (e.and this)).exists
  exact hc x hx (hb x hx)
theorem locally_bounded_total {f : S → S} (h : ∀ a, ∃ o, ∃ C : ℝ, ∀ᶠ b in 𝓝 a, dist (f b) o ≤ C) : ¬ Unary.VerticallyAsymptotic f := fun k =>
  locally_bounded (g := graph f) (fun a => let ⟨o, C, e⟩ := h a; ⟨o, C, e.mono fun b h x (e : f b = x) => e ▸ h⟩) (vertically_graph.mpr k)
theorem bounded {f : S → S} (o : S) (C : ℝ) (h : ∀ a, dist (f a) o ≤ C) : ¬ Unary.VerticallyAsymptotic f :=
  locally_bounded_total fun _ => ⟨o, C, .of_forall h⟩
theorem bounded_part (o : S) (C : ℝ) (h : ∀ a x, g a x → dist x o ≤ C) : ¬ VerticallyAsymptotic g :=
  locally_bounded fun _ => ⟨o, C, .of_forall h⟩
/-- A continuous function is not far from f(a) when it is close to a. -/
theorem continuous {f : S → S} (h : Continuous f) : ¬ Unary.VerticallyAsymptotic f :=
  locally_bounded_total fun a => ⟨f a, 1, (h.continuousAt.eventually (Metric.ball_mem_nhds _ one_pos)).mono fun _ k => (Metric.mem_ball.mp k).le⟩
theorem continuous_part {D : S → Prop} {f : S → S} (h : ∀ a, ContinuousAt f a) : ¬ VerticallyAsymptotic fun a b => D a ∧ f a = b :=
  locally_bounded fun a => ⟨f a, 1, ((h a).eventually (Metric.ball_mem_nhds _ one_pos)).mono fun _ k _ e => e.2 ▸ (Metric.mem_ball.mp k).le⟩

/-- The results are not much larger than the number. -/
theorem modest (o : S) (C : ℝ) (h : ∀ b x, g b x → dist x o ≤ dist b o + C) : ¬ VerticallyAsymptotic g :=
  locally_bounded fun a => ⟨o, dist a o + 1 + C, Filter.Eventually.mono (p := fun b => dist b a < 1) (Metric.ball_mem_nhds a one_pos) fun b k x e => by
    have := h b x e; have := dist_triangle b a o; linarith⟩
theorem modest_total {f : S → S} (o : S) (C : ℝ) (h : ∀ b, dist (f b) b ≤ C) : ¬ Unary.VerticallyAsymptotic f := fun k =>
  modest (g := graph f) o C (fun b x (e : f b = x) => by rw [← e]; have := h b; have := dist_triangle (f b) b o; linarith) (vertically_graph.mpr k)

theorem tends_part {D : S → Prop} {f : S → S} {l m : Filter S} [NeBot l] (d : ∀ᶠ a in l, D a) (t : Tendsto f l m) :
    Tends (fun a b => D a ∧ f a = b) l m :=
  ⟨(d.mono fun a h => ⟨f a, h, rfl⟩).frequently, fun _ k => (t.eventually k).mono fun _ h _ e => e.2 ▸ h⟩

/-! ### Horizontal asymptotes -/

/-- The results do not settle down in this direction. -/
def NoLimit (g : S → S → Prop) (l : Filter S) : Prop := ∀ y, ¬ Tends g l (𝓝 y)
/-- Nor do they get close to a slanted line. -/
def NoSlant [Zero S] [Add S] [Mul S] (g : S → S → Prop) (l : Filter S) : Prop :=
  ∀ m n, m ≠ 0 → ¬ ((∃ᶠ a in l, ∃ x, g a x) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, ∀ x, g a x → dist x (m * a + n) < ε)

omit [Directions S] in
/-- The function is not defined that far. -/
theorem nothing (h : ∀ᶠ a in l, ∀ x, ¬ g a x) : NoLimit g l := fun _ ⟨f, _⟩ => f (h.mono fun _ k ⟨x, e⟩ => k x e)
omit [Directions S] in
theorem nothing_slant [Zero S] [Add S] [Mul S] (h : ∀ᶠ a in l, ∀ x, ¬ g a x) : NoSlant g l := fun _ _ _ ⟨f, _⟩ => f (h.mono fun _ k ⟨x, e⟩ => k x e)

omit [Directions S] in
/-- Now and then, the results are as far as one wants. -/
theorem flees (o : S) (h : ∀ C : ℝ, ∃ᶠ a in l, ∃ x, g a x ∧ C ≤ dist x o) : NoLimit g l := fun y ⟨_, t⟩ => by
  obtain ⟨a, ⟨x, k, far⟩, e⟩ := ((h (dist y o + 1)).and_eventually (t _ (Metric.ball_mem_nhds y one_pos))).exists
  have := Metric.mem_ball.mp (e x k); have := dist_triangle x y o; linarith

omit [Directions S] in
/-- Now and then, the results are x, and now and then, they are y. -/
theorem two {x y : S} (n : 0 < dist x y) (hx : ∃ᶠ a in l, g a x) (hy : ∃ᶠ a in l, g a y) : NoLimit g l := fun z ⟨_, t⟩ => by
  have e := t _ (Metric.ball_mem_nhds z (half_pos n))
  obtain ⟨a, ha, ka⟩ := (hx.and_eventually e).exists
  obtain ⟨b, hb, kb⟩ := (hy.and_eventually e).exists
  have := Metric.mem_ball.mp (ka x ha); have := Metric.mem_ball.mp (kb y hb); have := dist_triangle_right x y z; linarith

/-! ### Oblique asymptotes -/

variable [Zero S] [Add S] [Mul S] {c : S → K}

omit [Directions S] in
/-- Now and then, the results are as few times larger than the number as one wants. -/
theorem slow (I : Seen c) (far : Tendsto (fun a => ‖c a‖) l atTop)
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ a in l, ∃ x, g a x ∧ ‖c x‖ ≤ ε * ‖c a‖) : NoSlant g l := fun m n m0 ⟨_, t⟩ => by
  have p : 0 < ‖c m‖ := norm_pos_iff.mpr fun e => m0 (I.zero m e)
  obtain ⟨a, ⟨x, k, s⟩, e, b⟩ := ((h (‖c m‖ / 2) (half_pos p)).and_eventually
    ((t 1 one_pos).and (far.eventually_ge_atTop ((1 + ‖c n‖) / (‖c m‖ / 2) + 1)))).exists
  have e := e x k
  rw [I.dist, I.add, I.mul, dist_comm, dist_eq_norm] at e
  have tri : ‖c m * c a‖ ≤ ‖c m * c a + c n - c x‖ + ‖c n‖ + ‖c x‖ := by
    calc ‖c m * c a‖ = ‖(c m * c a + c n - c x) - c n + c x‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  rw [norm_mul] at tri
  have : (1 + ‖c n‖) / (‖c m‖ / 2) < ‖c a‖ := by linarith
  rw [div_lt_iff₀ (half_pos p)] at this
  nlinarith

omit [Directions S] in
/-- Now and then, the results are as many times larger than the number as one wants. -/
theorem fast (I : Seen c) (far : Tendsto (fun a => ‖c a‖) l atTop)
    (h : ∀ C : ℝ, ∃ᶠ a in l, ∃ x, g a x ∧ C * ‖c a‖ ≤ ‖c x‖) : NoSlant g l := fun m n _ ⟨_, t⟩ => by
  obtain ⟨a, ⟨x, k, s⟩, e, b⟩ := ((h (‖c m‖ + 1)).and_eventually ((t 1 one_pos).and (far.eventually_ge_atTop (‖c n‖ + 1)))).exists
  have e := e x k
  rw [I.dist, I.add, I.mul, dist_eq_norm] at e
  have tri : ‖c x‖ ≤ ‖c x - (c m * c a + c n)‖ + (‖c m * c a‖ + ‖c n‖) := by
    calc ‖c x‖ = ‖(c x - (c m * c a + c n)) + (c m * c a + c n)‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  rw [norm_mul] at tri
  nlinarith

omit [Directions S] in
/-- Now and then, the results are close to those of a line, and now and then, to those of another one. -/
theorem slopes (I : Seen c) (far : Tendsto (fun a => ‖c a‖) l atTop) (p q : K) (pq : p ≠ q) (C : ℝ)
    (hp : ∃ᶠ a in l, ∃ x, g a x ∧ ‖c x - p * c a‖ ≤ C) (hq : ∃ᶠ a in l, ∃ x, g a x ∧ ‖c x - q * c a‖ ≤ C) :
    NoSlant g l := fun m n _ ⟨_, t⟩ => by
  have same (r : K) (hr : ∃ᶠ a in l, ∃ x, g a x ∧ ‖c x - r * c a‖ ≤ C) : r = c m := by
    by_contra ne
    have pos : 0 < ‖r - c m‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    obtain ⟨a, ⟨x, k, s⟩, e, b⟩ := (hr.and_eventually ((t 1 one_pos).and (far.eventually_ge_atTop ((C + 1 + ‖c n‖) / ‖r - c m‖)))).exists
    have e := e x k
    rw [I.dist, I.add, I.mul, dist_eq_norm] at e
    have tri : ‖(r - c m) * c a‖ ≤ ‖c x - (c m * c a + c n)‖ + ‖c x - r * c a‖ + ‖c n‖ := by
      calc ‖(r - c m) * c a‖ = ‖(c x - (c m * c a + c n)) - (c x - r * c a) + c n‖ := by ring_nf
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    rw [norm_mul] at tri
    rw [div_le_iff₀ pos] at b
    linarith
  exact pq ((same p hp).trans (same q hq).symm)
end

section
variable {K : Type*} [NormedField K] {g : K → K → Prop} {l : Filter K}

/-- Now and then, a step changes nothing. -/
theorem steps {h : K} (h0 : h ≠ 0) (s : Tendsto (· + h) l l) (k : ∃ᶠ a in l, ∃ x, g a x ∧ g (a + h) x) : NoSlant g l := fun m n m0 ⟨_, t⟩ => by
  have p : 0 < ‖m * h‖ := norm_pos_iff.mpr (mul_ne_zero m0 h0)
  have e := t _ (half_pos p)
  obtain ⟨a, ⟨x, u, v⟩, e, f⟩ := (k.and_eventually (e.and (s.eventually e))).exists
  have e := e x u; have f := f x v
  have := dist_triangle_left (m * a + n) (m * (a + h) + n) x
  rw [dist_eq_norm (m * a + n), show m * a + n - (m * (a + h) + n) = -(m * h) by ring, norm_neg] at this
  linarith

theorem steps_on {h : K} (h0 : h ≠ 0) (s : Tendsto (· + h) l l) (u x : ℕ → K) (t : Tendsto u atTop l) (d : ∀ n, g (u n) (x n))
    (e : ∀ n, g (u n + h) (x n)) : NoSlant g l := steps h0 s (t.frequently (.of_forall fun n => ⟨x n, d n, e n⟩))
theorem two_on {u v : ℕ → K} {x y : K} (ne : x ≠ y) (tu : Tendsto u atTop l) (tv : Tendsto v atTop l) (du : ∀ n, g (u n) x) (dv : ∀ n, g (v n) y) :
    NoLimit g l := two (dist_pos.mpr ne) (tu.frequently (.of_forall du)) (tv.frequently (.of_forall dv))

theorem shift (h : K) : Tendsto (· + h) (cobounded K) (cobounded K) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (fun a => ?_) (tendsto_atTop_add_const_right _ (-‖h‖) (tendsto_norm_cobounded_atTop (E := K)))
  have := norm_sub_le (a + h) h; rw [add_sub_cancel_right] at this; linarith
end

/-! ### For all directions at once -/

theorem not_horizontal_nat {g : ℕ → ℕ → Prop} (h : NoLimit g atTop) : ¬ HorizontallyAsymptotic g := by
  rintro ⟨y, _, rfl, t⟩; exact h y t
theorem not_oblique_nat {g : ℕ → ℕ → Prop} (h : NoSlant g atTop) : ¬ ObliquelyAsymptotic g := by
  rintro ⟨m, n, m0, _, rfl, t⟩; exact h m n m0 t
theorem not_horizontal_int {g : ℤ → ℤ → Prop} (h : NoLimit g atTop) (k : NoLimit g atBot) : ¬ HorizontallyAsymptotic g := by
  rintro ⟨y, _, rfl | rfl, t⟩; exacts [h y t, k y t]
theorem not_oblique_int {g : ℤ → ℤ → Prop} (h : NoSlant g atTop) (k : NoSlant g atBot) : ¬ ObliquelyAsymptotic g := by
  rintro ⟨m, n, m0, _, rfl | rfl, t⟩; exacts [h m n m0 t, k m n m0 t]
theorem not_horizontal_rat {g : ℚ → ℚ → Prop} (h : NoLimit g atTop) (k : NoLimit g atBot) : ¬ HorizontallyAsymptotic g := by
  rintro ⟨y, _, rfl | rfl, t⟩; exacts [h y t, k y t]
theorem not_oblique_rat {g : ℚ → ℚ → Prop} (h : NoSlant g atTop) (k : NoSlant g atBot) : ¬ ObliquelyAsymptotic g := by
  rintro ⟨m, n, m0, _, rfl | rfl, t⟩; exacts [h m n m0 t, k m n m0 t]
theorem not_horizontal_real {g : ℝ → ℝ → Prop} (h : NoLimit g atTop) (k : NoLimit g atBot) : ¬ HorizontallyAsymptotic g := by
  rintro ⟨y, _, rfl | rfl, t⟩; exacts [h y t, k y t]
theorem not_oblique_real {g : ℝ → ℝ → Prop} (h : NoSlant g atTop) (k : NoSlant g atBot) : ¬ ObliquelyAsymptotic g := by
  rintro ⟨m, n, m0, _, rfl | rfl, t⟩; exacts [h m n m0 t, k m n m0 t]
theorem not_horizontal_complex {g : ℂ → ℂ → Prop} (h : NoLimit g (cobounded ℂ)) : ¬ HorizontallyAsymptotic g := by
  rintro ⟨y, _, rfl, t⟩; exact h y t
theorem not_oblique_complex {g : ℂ → ℂ → Prop} (h : NoSlant g (cobounded ℂ)) : ¬ ObliquelyAsymptotic g := by
  rintro ⟨m, n, m0, _, rfl, t⟩; exact h m n m0 t

/-! ### Lines, and what becomes a line -/

section
variable {S : Type*} [PseudoMetricSpace S] [Directions S] [Zero S] [Add S] [Mul S] {f : S → S}
theorem line (m n : S) (m0 : m ≠ 0) {l : Filter S} (hl : l ∈ Directions.far) (h : ∀ᶠ a in l, f a = m * a + n) : Unary.ObliquelyAsymptotic f :=
  ⟨m, n, m0, l, hl, tendsto_nhds_of_eventually_eq (h.mono fun a e => by rw [e, dist_self])⟩
end
theorem settled {S : Type*} [PseudoMetricSpace S] [Directions S] {f : S → S} (y : S) {l : Filter S} (hl : l ∈ Directions.far) (h : ∀ᶠ a in l, f a = y) :
    Unary.HorizontallyAsymptotic f := ⟨y, l, hl, tendsto_nhds_of_eventually_eq h⟩

/-! ### Functions that repeat themselves -/

theorem periodic_steps {g : ℝ → ℝ → Prop} {p : ℝ} (p0 : 0 < p) (h : ∀ a x, g a x → g (a + p) x) (k : ∀ a x, g (a + p) x → g a x)
    {a x : ℝ} (e : g a x) : (∃ᶠ b in atTop, g b x) ∧ ∃ᶠ b in atBot, g b x := by
  have up (n : ℕ) : g (a + n * p) x := by
    induction n with
    | zero => simpa using e
    | succ n ih => have := h _ _ ih; rwa [show a + n * p + p = a + (n + 1 : ℕ) * p by push_cast; ring] at this
  have down (n : ℕ) : g (a + n * -p) x := by
    induction n with
    | zero => simpa using e
    | succ n ih => exact k _ _ (by rwa [show a + (n + 1 : ℕ) * -p + p = a + n * -p by push_cast; ring])
  constructor
  · exact (tendsto_atTop_add_const_left atTop a (tendsto_natCast_atTop_atTop.atTop_mul_const p0)).frequently (.of_forall up)
  · exact (tendsto_atBot_add_const_left atTop a (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (neg_neg_of_pos p0))).frequently (.of_forall down)
theorem periodic_real {g : ℝ → ℝ → Prop} {p : ℝ} (p0 : 0 < p) (h : ∀ a x, g a x ↔ g (a + p) x) {a b x y : ℝ} (ha : g a x) (hb : g b y)
    (n : x ≠ y) : ¬ HorizontallyAsymptotic g :=
  have ha := periodic_steps p0 (fun a x => (h a x).mp) (fun a x => (h a x).mpr) ha
  have hb := periodic_steps p0 (fun a x => (h a x).mp) (fun a x => (h a x).mpr) hb
  not_horizontal_real (two (dist_pos.mpr n) ha.1 hb.1) (two (dist_pos.mpr n) ha.2 hb.2)
theorem periodic_real_slant {g : ℝ → ℝ → Prop} {p : ℝ} (p0 : 0 < p) (h : ∀ a x, g a x ↔ g (a + p) x) {a x : ℝ} (ha : g a x) :
    ¬ ObliquelyAsymptotic g :=
  have ha := periodic_steps p0 (fun a x => (h a x).mp) (fun a x => (h a x).mpr) ha
  not_oblique_real (steps p0.ne' (tendsto_atTop_add_const_right _ _ tendsto_id) (ha.1.mono fun a k => ⟨x, k, (h a x).mp k⟩))
    (steps p0.ne' (tendsto_atBot_add_const_right _ _ tendsto_id) (ha.2.mono fun a k => ⟨x, k, (h a x).mp k⟩))

theorem periodic_far {g : ℂ → ℂ → Prop} {p : ℂ} (p0 : p ≠ 0) (h : ∀ a x, g a x ↔ g (a + p) x) {a x : ℂ} (e : g a x) :
    ∃ᶠ b in cobounded ℂ, g b x := by
  have up (n : ℕ) : g (a + n * p) x := by
    induction n with
    | zero => simpa using e
    | succ n ih => have := (h _ _).mp ih; rwa [show a + n * p + p = a + (n + 1 : ℕ) * p by push_cast; ring] at this
  refine Tendsto.frequently (f := fun n : ℕ => a + n * p) (l₁ := atTop) (p := fun b => g b x) ?_ (.of_forall up)
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (fun n : ℕ => ?_) (tendsto_atTop_add_const_right _ (-‖a‖) (tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr p0)))
  have := norm_sub_le (a + n * p) a
  rw [add_sub_cancel_left, norm_mul, Complex.norm_natCast] at this; linarith
theorem periodic_complex {g : ℂ → ℂ → Prop} {p : ℂ} (p0 : p ≠ 0) (h : ∀ a x, g a x ↔ g (a + p) x) {a b x y : ℂ} (ha : g a x) (hb : g b y)
    (n : x ≠ y) : ¬ HorizontallyAsymptotic g := not_horizontal_complex (two (dist_pos.mpr n) (periodic_far p0 h ha) (periodic_far p0 h hb))
theorem periodic_complex_slant {g : ℂ → ℂ → Prop} {p : ℂ} (p0 : p ≠ 0) (h : ∀ a x, g a x ↔ g (a + p) x) {a x : ℂ} (ha : g a x) :
    ¬ ObliquelyAsymptotic g := not_oblique_complex (steps p0 (shift p) ((periodic_far p0 h ha).mono fun a k => ⟨x, k, (h a x).mp k⟩))

/-! ### Following some numbers that go far away -/

theorem up {S : Type*} [Semiring S] [PartialOrder S] [IsStrictOrderedRing S] [Archimedean S] {u : ℕ → S} (h : ∀ n : ℕ, (n : S) ≤ u n) : Tendsto u atTop atTop :=
  tendsto_atTop_mono h tendsto_natCast_atTop_atTop
theorem down {S : Type*} [Ring S] [PartialOrder S] [IsStrictOrderedRing S] [Archimedean S] {u : ℕ → S} (h : ∀ n : ℕ, u n ≤ -(n : S)) : Tendsto u atTop atBot :=
  tendsto_atBot_mono h (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
theorem away {u : ℕ → ℂ} (h : ∀ n : ℕ, (n : ℝ) ≤ ‖u n‖) : Tendsto u atTop (cobounded ℂ) :=
  tendsto_norm_atTop_iff_cobounded.mp (tendsto_atTop_mono h tendsto_natCast_atTop_atTop)

section
variable {S K : Type*} [PseudoMetricSpace S] [NormedField K] [Zero S] [Add S] [Mul S] {g : S → S → Prop} {c : S → K} {l : Filter S}

/-- What the results are for a series of numbers is true now and then. -/
theorem often {P : S → Prop} (u : ℕ → S) (t : Tendsto u atTop l) (h : ∀ n, P (u n)) : ∃ᶠ a in l, P a := t.frequently (.of_forall h)
theorem later {P : S → ℝ → Prop} (u : ℕ → S) (t : Tendsto u atTop l) (h : ∀ n : ℕ, P (u n) n) (w : ∀ a r s, r ≤ s → P a s → P a r) (r : ℝ) :
    ∃ᶠ a in l, P a r :=
  t.frequently ((eventually_ge_atTop ⌈r⌉₊).mono fun n k => w _ _ _ ((Nat.le_ceil r).trans (by exact_mod_cast k)) (h n)).frequently

theorem flees_on (I : Seen c) (u x : ℕ → S) (t : Tendsto u atTop l) (d : ∀ n, g (u n) (x n)) (h : ∀ n : ℕ, (n : ℝ) ≤ ‖c (x n)‖) : NoLimit g l :=
  flees (x 0) fun C => by
    refine later (P := fun a r => ∃ x', g a x' ∧ r - ‖c (x 0)‖ ≤ dist x' (x 0)) u t (fun n => ⟨x n, d n, ?_⟩)
      (fun a r s rs ⟨x', k, e⟩ => ⟨x', k, by linarith⟩) (C + ‖c (x 0)‖) |>.mono fun a ⟨x', k, e⟩ => ⟨x', k, by linarith⟩
    rw [I.dist, dist_eq_norm]; have := norm_sub_norm_le (c (x n)) (c (x 0)); have := h n; linarith
theorem fast_on (I : Seen c) (far : Tendsto (fun a => ‖c a‖) l atTop) (u x : ℕ → S) (t : Tendsto u atTop l) (d : ∀ n, g (u n) (x n))
    (h : ∀ n : ℕ, n * ‖c (u n)‖ ≤ ‖c (x n)‖) : NoSlant g l :=
  fast I far <| later (P := fun a r => ∃ x, g a x ∧ r * ‖c a‖ ≤ ‖c x‖) u t (fun n => ⟨x n, d n, h n⟩) fun _ _ _ rs ⟨x, k, e⟩ =>
    ⟨x, k, (mul_le_mul_of_nonneg_right rs (norm_nonneg _)).trans e⟩
theorem slow_on (I : Seen c) (far : Tendsto (fun a => ‖c a‖) l atTop) (u x : ℕ → S) (t : Tendsto u atTop l) (d : ∀ n, g (u n) (x n))
    (h : ∀ n : ℕ, n * ‖c (x n)‖ ≤ ‖c (u n)‖) : NoSlant g l :=
  slow I far fun ε e => (later (P := fun a r => ∃ x, g a x ∧ r * ‖c x‖ ≤ ‖c a‖) u t (fun n => ⟨x n, d n, h n⟩)
    (fun _ _ _ rs ⟨x, k, e⟩ => ⟨x, k, (mul_le_mul_of_nonneg_right rs (norm_nonneg _)).trans e⟩) ε⁻¹).mono fun a ⟨x, k, i⟩ =>
      ⟨x, k, by rwa [inv_mul_le_iff₀ e] at i⟩
/-- The results stay in some ball. -/
theorem bounded_slant (I : Seen c) (far : Tendsto (fun a => ‖c a‖) l atTop) (C : ℝ) (h : ∀ a x, g a x → ‖c x‖ ≤ C) : NoSlant g l := fun m n m0 k =>
  slow I far (fun ε e => (k.1.and_eventually (far.eventually_ge_atTop (C / ε))).mono fun a ⟨⟨x, i⟩, j⟩ =>
    ⟨x, i, (h a x i).trans (by rwa [div_le_iff₀' e] at j)⟩) m n m0 k
theorem slopes_on (I : Seen c) (far : Tendsto (fun a => ‖c a‖) l atTop) (p q : K) (pq : p ≠ q) (C : ℝ) (u x v y : ℕ → S)
    (tu : Tendsto u atTop l) (tv : Tendsto v atTop l) (du : ∀ n, g (u n) (x n)) (dv : ∀ n, g (v n) (y n))
    (hu : ∀ n, ‖c (x n) - p * c (u n)‖ ≤ C) (hv : ∀ n, ‖c (y n) - q * c (v n)‖ ≤ C) : NoSlant g l :=
  slopes I far p q pq C (often u tu fun n => ⟨x n, du n, hu n⟩) (often v tv fun n => ⟨y n, dv n, hv n⟩)
end

/-! ### How far numbers of each kind are -/

theorem nat_top : Tendsto (fun a : ℕ => ‖(a : ℝ)‖) atTop atTop := tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop
theorem int_top : Tendsto (fun a : ℤ => ‖(a : ℝ)‖) atTop atTop := tendsto_norm_atTop_atTop.comp tendsto_intCast_atTop_atTop
theorem int_bot : Tendsto (fun a : ℤ => ‖(a : ℝ)‖) atBot atTop := tendsto_abs_atBot_atTop.comp (tendsto_intCast_atBot_iff.mpr tendsto_id)
theorem rat_top : Tendsto (fun a : ℚ => ‖(a : ℝ)‖) atTop atTop := tendsto_norm_atTop_atTop.comp (tendsto_ratCast_atTop_iff.mpr tendsto_id)
theorem rat_bot : Tendsto (fun a : ℚ => ‖(a : ℝ)‖) atBot atTop := tendsto_abs_atBot_atTop.comp (tendsto_ratCast_atBot_iff.mpr tendsto_id)
theorem real_top : Tendsto (fun a : ℝ => ‖a‖) atTop atTop := tendsto_norm_atTop_atTop
theorem real_bot : Tendsto (fun a : ℝ => ‖a‖) atBot atTop := tendsto_abs_atBot_atTop
theorem complex_far : Tendsto (fun a : ℂ => ‖a‖) (cobounded ℂ) atTop := tendsto_norm_cobounded_atTop

/-! ### For functions that are defined everywhere -/

section
variable {S : Type*} [PseudoMetricSpace S] [Directions S] {f : S → S}
theorem total_h (h : ¬ HorizontallyAsymptotic (graph f)) : ¬ Unary.HorizontallyAsymptotic f := mt horizontally_graph.mpr h
theorem total_o [Zero S] [Add S] [Mul S] (h : ¬ ObliquelyAsymptotic (graph f)) : ¬ Unary.ObliquelyAsymptotic f := mt obliquely_graph.mpr h
end

/-! ### Rounding -/

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
theorem round_near (n : ℕ) (x : K) (l : (n : K) ≤ x) (r : x < n + 1 / 2) : (Functions.nearest x : K) = n := by
  have n0 := n.cast_nonneg (α := K)
  have : ⌊x + 1 / 2⌋ = (n : ℤ) := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  rw [Functions.nearest_nonneg (n0.trans l), this, Int.cast_natCast]
theorem round_near_neg (n : ℕ) (x : K) (l : (n : K) ≤ -x) (r : -x < n + 1 / 2) : (Functions.nearest x : K) = -n := by
  rw [← neg_neg x, Functions.nearest_neg, Int.cast_neg, round_near n _ l r]
end

/-! ### Some sizes -/

theorem exp2_big (n : ℕ) : n * (2 * n) ≤ 2 ^ (2 * n) := by
  have h : ∀ n : ℕ, 2 * n ≤ 2 ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rcases n with _ | n
      · simp
      · rw [pow_succ]; have := Nat.one_le_two_pow (n := n); rw [pow_succ] at *; omega
  calc n * (2 * n) ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul n.lt_two_pow_self.le (h n)
    _ = _ := by rw [← pow_add, two_mul]
theorem exp10_big (n : ℕ) : n * (2 * n) ≤ 10 ^ (2 * n) := (exp2_big n).trans (Nat.pow_le_pow_left (by norm_num) _)
theorem factorial_big (n : ℕ) : n * (n + 2) ≤ (n + 2).factorial := by
  rw [Nat.factorial_succ (n + 1), Nat.mul_comm]
  exact Nat.mul_le_mul_left _ ((Nat.le_succ n).trans (Nat.self_le_factorial _))
theorem gamma_big (n : ℕ) : n * (n + 3) ≤ (n + 2).factorial := by
  rcases n with _ | n
  · simp
  · have := Nat.mul_le_mul_left ((n + 3) * (n + 2)) (n + 1).factorial_pos
    rw [Nat.factorial_succ (n + 2), Nat.factorial_succ (n + 1)]; nlinarith
theorem power_big (n : ℕ) {k : ℕ} (h : 2 ≤ k) : n * n ≤ n ^ k := by
  rcases Nat.eq_zero_or_pos n with rfl | p
  · simp
  · rw [← pow_two]; exact Nat.pow_le_pow_right p h
theorem inv_small (n : ℕ) : (n : ℝ) * ‖((n + 1 : ℝ))⁻¹‖ ≤ ‖(n + 1 : ℝ)‖ := by
  have n0 := n.cast_nonneg (α := ℝ)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; nlinarith
theorem power_up (n : ℕ) {k : ℕ} (h : 1 ≤ k) : n ≤ n ^ k := Nat.le_self_pow (by omega) n

end Odbas.FarAway
