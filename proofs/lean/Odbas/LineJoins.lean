import Odbas.LineFacts

/-! Lines that stand in some relation to two given lines: one that is parallel to both, or that crosses both… -/

namespace Odbas.LineJoins
open Line Lines Endorelation
variable {κ : ℝ}

theorem oblique_flip {x b : Line κ} (h : Oblique x b.reverse) : Oblique x b := by
  rw [Oblique, dot_reverse] at h; exact ⟨fun e => h.1 (by rw [e, neg_zero]), by rw [← neg_mul_neg]; exact h.2⟩
theorem par_flip {x b : Line κ} (h : Parallel x b.reverse) : Parallel x b := by
  rw [Parallel, dot_reverse, neg_mul_neg] at h; exact h
theorem nultra_flip {x b : Line κ} : NotUltraparallel x b.reverse ↔ NotUltraparallel x b := by
  rw [NotUltraparallel, NotUltraparallel, Ultraparallel, Ultraparallel, dot_reverse, neg_mul_neg]

/-- Turned around the point where two perpendicular lines meet. -/
def turned (a y : Line κ) (h : a.dot y = 0) (c s : ℝ) (k : c * c + s * s = 1) : Line κ :=
  ⟨c * a.x + s * y.x, c * a.y + s * y.y, c * a.z + s * y.z, by
    simp only [dot] at h; linear_combination c * c * a.unit + s * s * y.unit + 2 * c * s * h + k⟩
theorem turned_dot {a y : Line κ} {h : a.dot y = 0} {c s : ℝ} {k : c * c + s * s = 1} (v : Line κ) :
    (turned a y h c s k).dot v = c * a.dot v + s * y.dot v := by simp only [turned, dot]; ring

/-! ### Oblique to two lines, in the Euclidean and elliptic planes -/

theorem bessel (k : 0 ≤ κ) (a y b : Line κ) (h : a.dot y = 0) : a.dot b ^ 2 + y.dot b ^ 2 ≤ 1 := by
  have e : 1 - (a.dot b ^ 2 + y.dot b ^ 2) = (b.x - a.dot b * a.x - y.dot b * y.x) ^ 2 + (b.y - a.dot b * a.y - y.dot b * y.y) ^ 2
      + κ * (b.z - a.dot b * a.z - y.dot b * y.z) ^ 2 := by
    have ha := a.unit; have hb := b.unit; have hy := y.unit
    have hc : a.dot b = a.x * b.x + a.y * b.y + κ * (a.z * b.z) := rfl
    have hd : y.dot b = y.x * b.x + y.y * b.y + κ * (y.z * b.z) := rfl
    have hh : a.x * y.x + a.y * y.y + κ * (a.z * y.z) = 0 := h
    generalize a.dot b = c at *
    generalize y.dot b = d at *
    linear_combination -hb - c ^ 2 * ha - d ^ 2 * hy - 2 * c * hc - 2 * d * hd - 2 * c * d * hh
  have : 0 ≤ κ * (b.z - a.dot b * a.z - y.dot b * y.z) ^ 2 := by positivity
  nlinarith [sq_nonneg (b.x - a.dot b * a.x - y.dot b * y.x), sq_nonneg (b.y - a.dot b * a.y - y.dot b * y.y)]
theorem oblique_both (k : 0 ≤ κ) (a b : Line κ) : ∃ x, Oblique x a ∧ Oblique x b := by
  by_cases c0 : a.dot b = 0
  · refine ⟨turned a b c0 (3/5) (4/5) (by norm_num), ?_, ?_⟩
    · rw [Oblique, turned_dot, dot_self, dot_comm b a, c0]; norm_num
    · rw [Oblique, turned_dot, dot_self, c0]; norm_num
  obtain ⟨y, hy⟩ : ∃ y, a.dot y = 0 := perp_exists a
  have l := bessel k a y b hy
  have self {c s : ℝ} (k : c * c + s * s = 1) (c0 : c ≠ 0) (s0 : s ≠ 0) : Oblique (turned a y hy c s k) a := by
    have : 0 < s * s := mul_self_pos.mpr s0
    rw [Oblique, turned_dot, dot_self, dot_comm y a, hy, mul_zero, add_zero, mul_one]
    exact ⟨c0, by linarith⟩
  generalize hc : a.dot b = c at *
  generalize hd : y.dot b = d at *
  by_cases h : 3 * c + 4 * d ≠ 0 ∧ 4 * c ≠ 3 * d
  · refine ⟨turned a y hy (3/5) (4/5) (by norm_num), self _ (by norm_num) (by norm_num), ?_⟩
    have p : 0 < (4 * c - 3 * d) ^ 2 := by have := sub_ne_zero.mpr h.2; positivity
    rw [Oblique, turned_dot, hc, hd]
    exact ⟨fun e => h.1 (by linarith), by nlinarith⟩
  · refine ⟨turned a y hy (4/5) (3/5) (by norm_num), self _ (by norm_num) (by norm_num), ?_⟩
    have n1 : 4 * c + 3 * d ≠ 0 := fun e => by
      rw [not_and_or, not_not, not_not] at h
      rcases h with h | h <;> exact c0 (by linarith)
    have n2 : 3 * c - 4 * d ≠ 0 := fun e => by
      rw [not_and_or, not_not, not_not] at h
      rcases h with h | h <;> exact c0 (by linarith)
    have p : 0 < (3 * c - 4 * d) ^ 2 := by positivity
    rw [Oblique, turned_dot, hc, hd]
    exact ⟨fun e => n1 (by linarith), by nlinarith⟩

/-! ### In the hyperbolic plane -/

/-- What is perpendicular to both lines, when they have one in common: `a × b`. -/
def across (a b v : Line (-1)) : ℝ :=
  (a.y * b.z - a.z * b.y) * v.x + (a.z * b.x - a.x * b.z) * v.y + (a.x * b.y - a.y * b.x) * v.z
theorem gram (a b v : Line (-1)) :
    across a b v ^ 2 = a.dot b ^ 2 - 1 + a.dot v ^ 2 + b.dot v ^ 2 - 2 * a.dot b * a.dot v * b.dot v := by
  have ha : a.dot a = 1 := a.unit
  have hb : b.dot b = 1 := b.unit
  have hv : v.dot v = 1 := v.unit
  have e : across a b v ^ 2 = -(a.dot a * b.dot b * v.dot v + 2 * a.dot b * a.dot v * b.dot v - a.dot a * b.dot v ^ 2
      - b.dot b * a.dot v ^ 2 - v.dot v * a.dot b ^ 2) := by simp only [across, dot]; ring
  rw [e, ha, hb, hv]; ring
/-- A line that is as wanted to both, along the line that is perpendicular to both. -/
theorem beside_both (a b : Line (-1)) (h : 1 + a.dot b ≠ 0) {t r : ℝ}
    (k : 2 * t ^ 2 * (1 + a.dot b) + r ^ 2 * (a.dot b ^ 2 - 1) = (1 + a.dot b) ^ 2) :
    ∃ x : Line (-1), ∀ v : Line (-1), (1 + a.dot b) * x.dot v = t * (a.dot v + b.dot v) + r * across a b v := by
  let nx := a.y * b.z - a.z * b.y
  let ny := a.z * b.x - a.x * b.z
  let nz := -(a.x * b.y - a.y * b.x)
  have n : nx * nx + ny * ny - nz * nz = a.dot b ^ 2 - 1 := by
    have ha : a.dot a = 1 := a.unit
    have hb : b.dot b = 1 := b.unit
    have : nx * nx + ny * ny - nz * nz = a.dot b ^ 2 - a.dot a * b.dot b := by simp only [nx, ny, nz, dot]; ring
    rw [this, ha, hb]; ring
  have na : nx * a.x + ny * a.y - nz * a.z = 0 := by simp only [nx, ny, nz]; ring
  have nb : nx * b.x + ny * b.y - nz * b.z = 0 := by simp only [nx, ny, nz]; ring
  have hc : a.dot b = a.x * b.x + a.y * b.y + -1 * (a.z * b.z) := rfl
  have whole : ∀ v : Line (-1), nx * v.x + ny * v.y - nz * v.z = across a b v := fun v => by simp only [nx, ny, nz, across]; ring
  refine ⟨⟨(t * (a.x + b.x) + r * nx) / (1 + a.dot b), (t * (a.y + b.y) + r * ny) / (1 + a.dot b), (t * (a.z + b.z) + r * nz) / (1 + a.dot b), ?_⟩, fun v => ?_⟩
  · have ha := a.unit; have hb := b.unit
    generalize a.dot b = c at *
    field_simp
    linear_combination t ^ 2 * ha + t ^ 2 * hb - 2 * t ^ 2 * hc + 2 * t * r * na + 2 * t * r * nb + r ^ 2 * n + k
  · rw [← whole]
    have e (w : Line (-1)) : w.dot v = w.x * v.x + w.y * v.y + -1 * (w.z * v.z) := rfl
    rw [e a, e b, e]; field_simp; ring
private theorem across_left (a b : Line (-1)) : across a b a = 0 := by simp only [across]; ring
private theorem across_right (a b : Line (-1)) : across a b b = 0 := by simp only [across]; ring
theorem beside_dots {a b x : Line (-1)} (h : 1 + a.dot b ≠ 0) {t r : ℝ}
    (k : ∀ v : Line (-1), (1 + a.dot b) * x.dot v = t * (a.dot v + b.dot v) + r * across a b v) : x.dot a = t ∧ x.dot b = t := by
  constructor
  · have := k a; rw [dot_self, dot_comm b a, across_left] at this
    exact mul_left_cancel₀ h (by linear_combination this)
  · have := k b; rw [dot_self, across_right] at this
    exact mul_left_cancel₀ h (by linear_combination this)

/-- A line with an end of each of them, and nothing of the plane that one of them has and not this one: what meets
both of them, or has an end in common, also meets this one. -/
theorem diagonal (a b : Line (-1)) (h : 1 + a.dot b ≠ 0) : ∃ x : Line (-1), (x.dot a = 1 ∧ x.dot b = 1) ∧
    ∀ v : Line (-1), (1 + a.dot b) * x.dot v = a.dot v + b.dot v + across a b v := by
  obtain ⟨x, k⟩ := beside_both a b h (t := 1) (r := 1) (by ring)
  exact ⟨x, beside_dots h k, fun v => by rw [k]; ring⟩
theorem parallel_both (a b : Line (-1)) : ∃ x, Parallel x a ∧ Parallel x b := by
  by_cases h : 1 + a.dot b = 0
  · exact ⟨a, par_refl a, by rw [Parallel, show a.dot b = -1 by linarith]; norm_num⟩
  · obtain ⟨x, ⟨p, q⟩, _⟩ := diagonal a b h
    exact ⟨x, by rw [Parallel, p, one_mul], by rw [Parallel, q, one_mul]⟩
private theorem join_apart (a b : Line (-1)) (big : 1 < a.dot b) :
    ∃ u, NotUltraparallel a u ∧ NotUltraparallel b u ∧ ∀ v, NotUltraparallel a v → NotUltraparallel b v → NotUltraparallel u v := by
  obtain ⟨x, ⟨p, q⟩, k⟩ := diagonal a b (by linarith)
  refine ⟨x, ?_, ?_, fun v hp hq => ?_⟩
  · rw [NotUltraparallel, Ultraparallel, dot_comm, p]; norm_num
  · rw [NotUltraparallel, Ultraparallel, dot_comm, q]; norm_num
  · rw [NotUltraparallel, Ultraparallel, not_lt] at *
    have g := gram a b v
    have k := k v
    generalize a.dot b = c at *
    generalize a.dot v = p at *
    generalize b.dot v = q at *
    generalize across a b v = e at *
    have ⟨p1, p2⟩ := abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr hp)
    have ⟨q1, q2⟩ := abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr hq)
    have up : e ≤ 1 + c - p - q := (le_abs_self _).trans <| abs_le_of_sq_le_sq (by nlinarith [mul_nonneg (show 0 ≤ 1 + c by linarith) (mul_nonneg (sub_nonneg.mpr p2) (sub_nonneg.mpr q2))]) (by linarith)
    have down : -e ≤ 1 + c + p + q := (le_abs_self _).trans <| abs_le_of_sq_le_sq (by
      nlinarith [mul_nonneg (show 0 ≤ 1 + c by linarith) (mul_nonneg (show 0 ≤ 1 + p by linarith) (show 0 ≤ 1 + q by linarith))]) (by linarith)
    refine abs_le_one_iff_mul_self_le_one.mp (abs_le.mpr ⟨?_, ?_⟩)
    · exact le_of_mul_le_mul_left (by linarith) (show 0 < 1 + c by linarith)
    · exact le_of_mul_le_mul_left (by linarith) (show 0 < 1 + c by linarith)
theorem nultra_join (a b : Line (-1)) :
    ∃ u, NotUltraparallel a u ∧ NotUltraparallel b u ∧ ∀ v, NotUltraparallel a v → NotUltraparallel b v → NotUltraparallel u v := by
  by_cases h : NotUltraparallel a b
  · exact ⟨b, h, nultra_refl b, fun v _ k => k⟩
  have h : 1 < a.dot b * a.dot b := not_not.mp h
  rcases le_or_gt 0 (a.dot b) with s | s
  · exact join_apart a b (by nlinarith)
  · obtain ⟨u, p, q, r⟩ := join_apart a b.reverse (by rw [dot_reverse]; nlinarith)
    exact ⟨u, p, nultra_comm _ _ (nultra_flip.mp (nultra_comm _ _ q)), fun v k l => r v k (nultra_comm _ _ (nultra_flip.mpr (nultra_comm _ _ l)))⟩
/-- Two perpendicular lines have four common parallels: each has an end in common with two of the others, and none with the last. -/
theorem par_no_join : ¬ ∃ u : Line (-1), Parallel east u ∧ Parallel north u ∧ ∀ v, Parallel east v → Parallel north v → Parallel u v := fun ⟨u, p, q, r⟩ => by
  have hu := u.unit
  simp only [Parallel, dot, flat] at p q
  have p : u.x * u.x = 1 := by linarith
  have q : u.y * u.y = 1 := by linarith
  have z : u.z * u.z = 1 := by linarith
  have := r ⟨u.x, u.y, -u.z, by linarith⟩ (by simp only [Parallel, dot, flat]; linarith) (by simp only [Parallel, dot, flat]; linarith)
  simp only [Parallel, dot] at this
  rw [show u.x * u.x + u.y * u.y + -1 * (u.z * -u.z) = 3 by linarith] at this; norm_num at this

/-! Far away: lines that are near one point of the edge of the plane. -/

private theorem large {α β γ δ : ℝ} (a : α ≠ 0) (c : γ ≠ 0) : ∃ s, 1 < (β + s * α) * (β + s * α) ∧ 1 < (δ + s * γ) * (δ + s * γ) := by
  have a' := abs_pos.mpr a; have c' := abs_pos.mpr c
  have hb := abs_nonneg β; have hd := abs_nonneg δ
  let s := (2 + |β|) / |α| + (2 + |δ|) / |γ|
  have s0 : 0 < s := by positivity
  have one {α β : ℝ} (a : 0 < |α|) (h : (2 + |β|) / |α| ≤ s) : 1 < (β + s * α) * (β + s * α) := by
    rw [div_le_iff₀ a] at h
    have : |s * α| = s * |α| := by rw [abs_mul, abs_of_pos s0]
    have t := abs_sub_abs_le_abs_sub (s * α) (-β)
    rw [abs_neg, sub_neg_eq_add, add_comm (s * α)] at t
    have t : 2 ≤ |β + s * α| := by linarith
    rw [← abs_mul_abs_self]; nlinarith
  exact ⟨s, one a' (le_add_of_nonneg_right (by positivity)), one c' (le_add_of_nonneg_left (by positivity))⟩
/-- `(c, s, 1)` is on the edge of the plane. -/
private theorem edge (a b : Line (-1)) (c s : ℝ) (k : c * c + s * s = 1) (ha : a.x * c + a.y * s - a.z ≠ 0) (hb : b.x * c + b.y * s - b.z ≠ 0) :
    ∃ x, Ultraparallel x a ∧ Ultraparallel x b := by
  obtain ⟨t, p, q⟩ := large (β := -(a.x * s) + a.y * c) (δ := -(b.x * s) + b.y * c) ha hb
  refine ⟨⟨-s + t * c, c + t * s, t, by linear_combination (1 + t * t) * k⟩, ?_, ?_⟩
  · simp only [Ultraparallel, dot]; convert p using 2 <;> ring
  · simp only [Ultraparallel, dot]; convert q using 2 <;> ring
theorem ultra_both (a b : Line (-1)) : ∃ x, Ultraparallel x a ∧ Ultraparallel x b := by
  by_contra n
  have e (c s : ℝ) (k : c * c + s * s = 1) : a.x * c + a.y * s - a.z = 0 ∨ b.x * c + b.y * s - b.z = 0 := by
    by_contra h; rw [not_or] at h; exact n (edge a b c s k h.1 h.2)
  have no {a : Line (-1)} (x : a.x = 0) (y : a.y = 0) (z : a.z = 0) : False := by have := a.unit; rw [x, y, z] at this; norm_num at this
  have e1 := e 1 0 (by norm_num); have e2 := e (-1) 0 (by norm_num); have e3 := e 0 1 (by norm_num)
  have e4 := e 0 (-1) (by norm_num); have e5 := e (3/5) (4/5) (by norm_num)
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;> rcases e4 with e4 | e4 <;> rcases e5 with e5 | e5 <;>
    first
      | exact no (a := a) (by linarith) (by linarith) (by linarith)
      | exact no (a := b) (by linarith) (by linarith) (by linarith)
theorem npar_far (a b : Line (-1)) : ∃ x, NotParallel x a ∧ NotParallel x b :=
  (ultra_both a b).imp fun _ h => ⟨fun e => by have := h.1; rw [Ultraparallel, show _ = (1 : ℝ) from e] at this; exact lt_irrefl _ this,
    fun e => by have := h.2; rw [Ultraparallel, show _ = (1 : ℝ) from e] at this; exact lt_irrefl _ this⟩

/-! Oblique to both: a diagonal, turned a little. -/

private theorem oblique_of {x a b : Line (-1)} {t : ℝ} (h : x.dot a = t ∧ x.dot b = t) (t0 : 0 < t) (t1 : t * t < 1) : Oblique x a ∧ Oblique x b := by
  rw [Oblique, Oblique, h.1, h.2]; exact ⟨⟨t0.ne', t1⟩, t0.ne', t1⟩
private theorem oblique_pos (a b : Line (-1)) (h : 0 < 1 + a.dot b) : ∃ x, Oblique x a ∧ Oblique x b := by
  rcases lt_trichotomy (a.dot b) 1 with l | l | l
  · obtain ⟨x, k⟩ := beside_both a b h.ne' (t := √((3 + a.dot b) / 4)) (r := √(1 / 2)) (by
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by norm_num)]; ring)
    refine ⟨x, oblique_of (beside_dots h.ne' k) (Real.sqrt_pos.mpr (by linarith)) ?_⟩
    rw [Real.mul_self_sqrt (by linarith)]; linarith
  · obtain ⟨y, hy⟩ := perp_exists a
    have hy : a.dot y = 0 := hy
    have key (y : Line (-1)) (hy : a.dot y = 0) (n : y.dot b ≤ 0) : ∃ x, Oblique x a ∧ Oblique x b := by
      let K := -y.dot b
      have K0 : 0 ≤ K := neg_nonneg.mpr n
      let t := 1 / (2 * (1 + K))
      have t0 : 0 < t := by positivity
      have e : t * (2 * (1 + K)) = 1 := by show 1 / (2 * (1 + K)) * _ = 1; field_simp
      have t2 : t ≤ 1 / 2 := by nlinarith [mul_nonneg t0.le K0]
      have d : 0 < 1 + t * t := by positivity
      have small : 2 * t * K < 1 - t * t := by nlinarith
      refine ⟨turned a y hy ((1 - t * t) / (1 + t * t)) (2 * t / (1 + t * t)) (by field_simp; ring), ?_, ?_⟩
      · rw [Oblique, turned_dot, dot_self, dot_comm y a, hy, mul_zero, add_zero, mul_one]
        have c0 : 0 < (1 - t * t) / (1 + t * t) := div_pos (by nlinarith) d
        have c1 : (1 - t * t) / (1 + t * t) < 1 := by rw [div_lt_one d]; nlinarith
        exact ⟨c0.ne', by nlinarith⟩
      · have v : (1 - t * t) / (1 + t * t) * a.dot b + 2 * t / (1 + t * t) * y.dot b = (1 - t * t - 2 * t * K) / (1 + t * t) := by
          rw [l]; show _ = (1 - t * t - 2 * t * -y.dot b) / (1 + t * t); field_simp; ring
        rw [Oblique, turned_dot, v]
        have c0 : 0 < (1 - t * t - 2 * t * K) / (1 + t * t) := div_pos (by linarith) d
        have c1 : (1 - t * t - 2 * t * K) / (1 + t * t) < 1 := by rw [div_lt_one d]; nlinarith [mul_nonneg t0.le K0]
        exact ⟨c0.ne', by nlinarith⟩
    rcases le_total (y.dot b) 0 with n | n
    · exact key y hy n
    · exact key y.reverse (by rw [dot_reverse, hy, neg_zero]) (by rw [reverse_dot]; linarith)
  · have p : 0 < a.dot b - 1 := by linarith
    obtain ⟨x, k⟩ := beside_both a b h.ne' (t := 1 / 2) (r := √((a.dot b + 1 / 2) / (a.dot b - 1))) (by
      rw [Real.sq_sqrt (by positivity), show a.dot b ^ 2 - 1 = (a.dot b - 1) * (1 + a.dot b) by ring]; field_simp; ring)
    exact ⟨x, oblique_of (beside_dots h.ne' k) (by norm_num) (by norm_num)⟩
theorem oblique_far (a b : Line (-1)) : ∃ x, Oblique x a ∧ Oblique x b := by
  rcases lt_or_ge 0 (1 + a.dot b) with h | h
  · exact oblique_pos a b h
  · obtain ⟨x, p, q⟩ := oblique_pos a b.reverse (by rw [dot_reverse]; linarith)
    exact ⟨x, p, oblique_flip q⟩

/-! ### With or without a direction -/

section
variable {S : Type} {R : Line κ → Line κ → Prop} {R' : S → S → Prop} (m : Model R' R)
include m
theorem joins (h : ∀ a b, ∃ u, R a u ∧ R b u ∧ ∀ v, R a v → R b v → R u v) : HasJoins R' := fun s t => by
  obtain ⟨a, rfl⟩ := m.all s; obtain ⟨b, rfl⟩ := m.all t
  obtain ⟨u, p, q, r⟩ := h a b
  refine ⟨m.of u, (m.rel _ _).mpr p, (m.rel _ _).mpr q, fun v hv hw => ?_⟩
  obtain ⟨v, rfl⟩ := m.all v
  exact (m.rel _ _).mpr (r v ((m.rel _ _).mp hv) ((m.rel _ _).mp hw))
theorem not_joins (a b : Line κ) (h : ¬ ∃ u, R a u ∧ R b u ∧ ∀ v, R a v → R b v → R u v) : ¬ HasJoins R' := fun g => by
  obtain ⟨u, p, q, r⟩ := g (m.of a) (m.of b)
  obtain ⟨u, rfl⟩ := m.all u
  exact h ⟨u, (m.rel _ _).mp p, (m.rel _ _).mp q, fun v hv hw => (m.rel _ _).mp (r (m.of v) ((m.rel _ _).mpr hv) ((m.rel _ _).mpr hw))⟩
theorem flipped (a b : S) : R' a b ↔ R' b a := by
  obtain ⟨a, rfl⟩ := m.all a; obtain ⟨b, rfl⟩ := m.all b
  rw [m.rel, m.rel]; exact ⟨m.comm a b, m.comm b a⟩
theorem meets_iff : HasMeets R' ↔ HasJoins R' := by
  have f := flipped m
  constructor <;> exact fun h a b => (h a b).imp fun u ⟨p, q, r⟩ => ⟨(f _ _).mp p, (f _ _).mp q, fun v k l => (f _ _).mp (r v ((f _ _).mp k) ((f _ _).mp l))⟩
theorem upwardDirected (h : ∀ a b, ∃ x, R x a ∧ R x b) : UpwardDirected R' := fun s t =>
  (downwardDirected m h s t).imp fun _ k => ⟨(flipped m _ _).mp k.1, (flipped m _ _).mp k.2⟩
end

end Odbas.LineJoins
