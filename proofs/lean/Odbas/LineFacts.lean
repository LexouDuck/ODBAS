import Odbas.Lines

/-! What holds for the relations between lines: a few lines to refute things with, and the lines
that exist beside given ones. `κ` is the curvature of the plane, see `Odbas/Lines.lean`. -/

namespace Odbas.Lines
open Line
variable {κ : ℝ}

noncomputable section

/-! ### Lines to refute things with -/

/-- Those that go through the same point in all three planes. -/
def flat (x y : ℝ) (h : x * x + y * y = 1) : Line κ := ⟨x, y, 0, by linear_combination h⟩

abbrev east : Line κ := flat 1 0 (by norm_num)
abbrev north : Line κ := flat 0 1 (by norm_num)
abbrev steep : Line κ := flat (3/5) (4/5) (by norm_num)
abbrev shallow : Line κ := flat (4/5) (3/5) (by norm_num)
abbrev falling : Line κ := flat (3/5) (-4/5) (by norm_num)
abbrev back : Line κ := flat (-3/5) (4/5) (by norm_num)
abbrev down : Line κ := flat (-3/5) (-4/5) (by norm_num)
/-- Parallel to `east`, in the Euclidean plane. -/
abbrev beside : Line 0 := ⟨1, 0, 1, by norm_num⟩
/-- Perpendicular to all the flat ones, in the elliptic plane. -/
abbrev pole : Line 1 := ⟨0, 0, 1, by norm_num⟩
/-- They have a common end, and one with `east`, in the hyperbolic plane. -/
abbrev limit : Line (-1) := ⟨1, 1, 1, by norm_num⟩
abbrev limit' : Line (-1) := ⟨1, -1, 1, by norm_num⟩
/-- Ultraparallel to `east`, in the hyperbolic plane. -/
abbrev far : Line (-1) := ⟨5/3, 0, 4/3, by norm_num⟩
abbrev far' : Line (-1) := ⟨5/3, 0, -4/3, by norm_num⟩

/-- Compares two of these lines. -/
macro "lines" : tactic => `(tactic| norm_num [Perpendicular, Oblique, Acute, Obtuse, Parallel,
  NotParallel, Ultraparallel, NotUltraparallel, dot, flat])
/-- Two of these lines are not the same. -/
macro "distinct" : tactic => `(tactic| (rw [Ne, Line.ext_iff]; norm_num [reverse, flat]))

/-! ### On itself -/

theorem perp_irrefl (a : Line κ) : ¬ Perpendicular a a := by simp [Perpendicular, dot_self]
theorem oblique_irrefl (a : Line κ) : ¬ Oblique a a := by simp [Oblique, dot_self]
theorem acute_irrefl (a : Line κ) : ¬ Acute a a := by simp [Acute, dot_self]
theorem obtuse_irrefl (a : Line κ) : ¬ Obtuse a a := by
  simp only [Obtuse, dot_self]; norm_num
theorem par_refl (a : Line κ) : Parallel a a := by simp [Parallel, dot_self]
theorem npar_irrefl (a : Line κ) : ¬ NotParallel a a := fun h => h (par_refl a)
theorem ultra_irrefl (a : Line κ) : ¬ Ultraparallel a a := by simp [Ultraparallel, dot_self]
theorem nultra_refl (a : Line κ) : NotUltraparallel a a := ultra_irrefl a

/-! ### There is always one -/

theorem exists_root {s : ℝ} (h : 0 < s) : ∃ r, r * r = s ∧ r ≠ 0 :=
  ⟨√s, Real.mul_self_sqrt h.le, (Real.sqrt_pos.mpr h).ne'⟩

theorem perp_exists (a : Line κ) : ∃ x, Perpendicular a x := by
  by_cases h : 0 < a.x * a.x + a.y * a.y
  · obtain ⟨r, hr, r0⟩ := exists_root h
    refine ⟨flat (-a.y / r) (a.x / r) ?_, ?_⟩
    · field_simp; linear_combination -hr
    · simp only [Perpendicular, dot, flat]; field_simp; ring
  · have hx : a.x = 0 := by nlinarith [mul_self_nonneg a.x, mul_self_nonneg a.y]
    exact ⟨east, by simp [Perpendicular, dot, flat, hx]⟩

/-- At any angle, given by its cosine `c` and its sine `s`. -/
theorem at_angle (a : Line κ) {c s : ℝ} (h : c * c + s * s = 1) : ∃ x, a.dot x = c := by
  obtain ⟨u, hu⟩ := perp_exists a
  have ha := a.unit; have h1 := u.unit; simp only [Perpendicular, dot] at hu
  refine ⟨⟨c * a.x + s * u.x, c * a.y + s * u.y, c * a.z + s * u.z, ?_⟩, ?_⟩
  · linear_combination c * c * ha + s * s * h1 + 2 * c * s * hu + h
  · simp only [dot]; linear_combination c * ha + s * hu

theorem oblique_exists (a : Line κ) : ∃ x, Oblique a x := by
  obtain ⟨x, h⟩ := at_angle a (c := 3/5) (s := 4/5) (by norm_num)
  exact ⟨x, by rw [Oblique, h]; norm_num⟩
theorem acute_exists (a : Line κ) : ∃ x, Acute a x := by
  obtain ⟨x, h⟩ := at_angle a (c := 3/5) (s := 4/5) (by norm_num)
  exact ⟨x, by rw [Acute, h]; norm_num⟩
theorem obtuse_exists (a : Line κ) : ∃ x, Obtuse a x := by
  obtain ⟨x, h⟩ := at_angle a (c := -3/5) (s := 4/5) (by norm_num)
  exact ⟨x, by rw [Obtuse, h]; norm_num⟩
theorem npar_exists (a : Line κ) : ∃ x, NotParallel a x := by
  obtain ⟨x, h⟩ := perp_exists a
  exact ⟨x, by rw [Perpendicular] at h; rw [NotParallel, Parallel, h]; norm_num⟩
/-- In the hyperbolic plane, at any distance: a·x = c, where c² − s² = 1. -/
theorem at_distance (a : Line (-1)) {c s : ℝ} (h : c * c - s * s = 1) : ∃ x, a.dot x = c := by
  have ha := a.unit
  obtain ⟨r, hr, r0⟩ := exists_root (s := a.x * a.x + a.y * a.y) (by nlinarith [mul_self_nonneg a.z])
  -- w = (p, q, r) is a point of the line a
  obtain ⟨p, hp⟩ : ∃ p, p * r = a.x * a.z := ⟨a.x * a.z / r, by field_simp⟩
  obtain ⟨q, hq⟩ : ∃ q, q * r = a.y * a.z := ⟨a.y * a.z / r, by field_simp⟩
  have hw : p * p + q * q - r * r = -1 := by
    have : r * r * (p * p + q * q - r * r + 1) = 0 := by
      linear_combination (p * r + a.x * a.z) * hp + (q * r + a.y * a.z) * hq
        - a.z * a.z * hr + r * r * (- hr - ha)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (mul_self_eq_zero.mp h) r0
    · linarith
  have h0 : a.x * p + a.y * q - a.z * r = 0 := by
    have : r * (a.x * p + a.y * q - a.z * r) = 0 := by
      linear_combination a.x * hp + a.y * hq - a.z * hr
    exact (mul_eq_zero.mp this).resolve_left r0
  refine ⟨⟨c * a.x + s * p, c * a.y + s * q, c * a.z + s * r, ?_⟩, ?_⟩
  · linear_combination c * c * ha + s * s * hw + 2 * c * s * h0 + h
  · simp only [dot]; linear_combination c * ha + s * h0
theorem ultra_exists (a : Line (-1)) : ∃ x, Ultraparallel a x := by
  obtain ⟨x, h⟩ := at_distance a (c := 5/3) (s := 4/3) (by norm_num)
  exact ⟨x, by rw [Ultraparallel, h]; norm_num⟩

/-- The line in the middle of the angle between two others, or of the space between them. -/
theorem middle (a b : Line κ) {s : ℝ} (hs : s * s = 1) (h : 0 < 1 + s * a.dot b) :
    ∃ x, a.dot x * a.dot x = (1 + s * a.dot b) / 2 ∧ x.dot b = s * a.dot x := by
  obtain ⟨r, hr, r0⟩ := exists_root (s := 2 * (1 + s * a.dot b)) (by linarith)
  have ha := a.unit; have hb := b.unit
  have ht : a.x * b.x + a.y * b.y + κ * (a.z * b.z) = a.dot b := rfl
  have hx : ((a.x + s * b.x) / r) * ((a.x + s * b.x) / r) + ((a.y + s * b.y) / r) * ((a.y + s * b.y) / r)
      + κ * (((a.z + s * b.z) / r) * ((a.z + s * b.z) / r)) = 1 := by
    field_simp; linear_combination ha + s * s * hb + 2 * s * ht + hs - hr
  have h1 : a.dot ⟨_, _, _, hx⟩ = (1 + s * a.dot b) / r := by
    show a.x * _ + a.y * _ + κ * (a.z * _) = _
    field_simp; linear_combination ha + s * ht
  refine ⟨⟨_, _, _, hx⟩, ?_, ?_⟩
  · rw [h1]; field_simp; linear_combination -hr
  · rw [h1]; show _ * b.x + _ * b.y + κ * (_ * b.z) = _
    field_simp; linear_combination ht + s * hb - a.dot b * hs


theorem oblique_between (a b : Line κ) (h : Oblique a b) : ∃ x, Oblique a x ∧ Oblique x b := by
  obtain ⟨h0, h1⟩ := h
  obtain ⟨x, h2, h3⟩ := middle a b (s := 1) (by norm_num) (by nlinarith [mul_self_nonneg (a.dot b + 1)])
  rw [one_mul] at h2 h3
  have : Oblique a x := ⟨fun e => by rw [e] at h2; nlinarith, by nlinarith⟩
  exact ⟨x, this, by rw [Oblique, h3]; exact this⟩
theorem acute_between (a b : Line κ) (h : Acute a b) : ∃ x, Acute a x ∧ Acute x b := by
  obtain ⟨h0, h1⟩ := h
  obtain ⟨x, h2, h3⟩ := middle a b (s := 1) (by norm_num) (by linarith)
  rw [one_mul] at h2 h3
  -- the middle one, in the direction that makes the angle acute
  rcases lt_or_ge 0 (a.dot x) with p | p
  · have : Acute a x := ⟨p, by nlinarith⟩
    exact ⟨x, this, by rw [Acute, h3]; exact this⟩
  · have : Acute a x.reverse := by rw [Acute, dot_reverse]; constructor <;> nlinarith
    exact ⟨x.reverse, this, by rw [Acute, reverse_dot, h3, ← dot_reverse]; exact this⟩
theorem obtuse_between (a b : Line κ) (h : Obtuse a b) : ∃ x, Obtuse a x ∧ Obtuse x b := by
  obtain ⟨h0, h1⟩ := h
  obtain ⟨x, h2, h3⟩ := middle a b (s := 1) (by norm_num) (by linarith)
  rw [one_mul] at h2 h3
  rcases lt_or_ge (a.dot x) 0 with p | p
  · have : Obtuse a x := ⟨p, by nlinarith⟩
    exact ⟨x, this, by rw [Obtuse, h3]; exact this⟩
  · have : Obtuse a x.reverse := by rw [Obtuse, dot_reverse]; constructor <;> nlinarith
    exact ⟨x.reverse, this, by rw [Obtuse, reverse_dot, h3, ← dot_reverse]; exact this⟩
theorem npar_between (a b : Line κ) (h : NotParallel a b) :
    ∃ x, NotParallel a x ∧ NotParallel x b := by
  rw [NotParallel, Parallel] at h
  have key : ∀ s : ℝ, s * s = 1 → 0 < 1 + s * a.dot b → ∃ x, NotParallel a x ∧ NotParallel x b := by
    intro s hs p
    obtain ⟨x, h2, h3⟩ := middle a b hs p
    have : a.dot x * a.dot x ≠ 1 := fun e => h (by
      have : s * a.dot b = 1 := by linarith
      calc a.dot b * a.dot b = (s * a.dot b) * (s * a.dot b) := by linear_combination -(a.dot b * a.dot b) * hs
        _ = 1 := by rw [this, one_mul])
    exact ⟨x, this, by rw [NotParallel, Parallel, h3]; intro e; exact this (by linear_combination e - a.dot x * a.dot x * hs)⟩
  rcases lt_or_ge (-1) (a.dot b) with p | p
  · exact key 1 (by norm_num) (by linarith)
  · exact key (-1) (by norm_num) (by linarith)
theorem ultra_between (a b : Line κ) (h : Ultraparallel a b) :
    ∃ x, Ultraparallel a x ∧ Ultraparallel x b := by
  rw [Ultraparallel] at h
  have key : ∀ s : ℝ, s * s = 1 → 1 < s * a.dot b → ∃ x, Ultraparallel a x ∧ Ultraparallel x b := by
    intro s hs p
    obtain ⟨x, h2, h3⟩ := middle a b hs (by linarith)
    have : 1 < a.dot x * a.dot x := by linarith
    exact ⟨x, this, by rw [Ultraparallel, h3]; linarith [show s * a.dot x * (s * a.dot x) = a.dot x * a.dot x by linear_combination a.dot x * a.dot x * hs]⟩
  rcases lt_or_ge 0 (a.dot b) with p | p
  · exact key 1 (by norm_num) (by nlinarith)
  · exact key (-1) (by norm_num) (by nlinarith)

/-! ### Three lines -/

/-- Only on a sphere are there triangles with three right angles. -/
theorem no_three_perpendicular (k : κ ≤ 0) (a b c : Line κ) (ab : Perpendicular a b)
    (bc : Perpendicular b c) (ac : Perpendicular a c) : False := by
  have ha := a.unit; have hb := b.unit; have hc := c.unit
  simp only [Perpendicular, dot] at ab bc ac
  -- the determinant of the products of the three is κ times a square
  have key : (1 : ℝ) = κ * (a.x * (b.y * c.z - b.z * c.y) - a.y * (b.x * c.z - b.z * c.x)
      + a.z * (b.x * c.y - b.y * c.x)) ^ 2 := by
    calc (1 : ℝ) = (a.x * a.x + a.y * a.y + κ * (a.z * a.z))
          * ((b.x * b.x + b.y * b.y + κ * (b.z * b.z)) * (c.x * c.x + c.y * c.y + κ * (c.z * c.z))
            - (b.x * c.x + b.y * c.y + κ * (b.z * c.z)) ^ 2)
        - (a.x * b.x + a.y * b.y + κ * (a.z * b.z))
          * ((a.x * b.x + a.y * b.y + κ * (a.z * b.z)) * (c.x * c.x + c.y * c.y + κ * (c.z * c.z))
            - 2 * (b.x * c.x + b.y * c.y + κ * (b.z * c.z)) * (a.x * c.x + a.y * c.y + κ * (a.z * c.z)))
        - (a.x * c.x + a.y * c.y + κ * (a.z * c.z)) ^ 2 * (b.x * b.x + b.y * b.y + κ * (b.z * b.z)) := by
          rw [ha, hb, hc, ab, bc, ac]; norm_num
      _ = _ := by ring
  nlinarith [sq_nonneg (a.x * (b.y * c.z - b.z * c.y) - a.y * (b.x * c.z - b.z * c.x)
      + a.z * (b.x * c.y - b.y * c.x))]

/-- Parallel lines make the same angles, except in the hyperbolic plane. -/
theorem par_dot (k : 0 ≤ κ) {a b : Line κ} (ab : Parallel a b) (c : Line κ) :
    a.dot c = a.dot b * b.dot c := by
  have ha := a.unit; have hb := b.unit
  rw [Parallel] at ab
  have ht : a.x * b.x + a.y * b.y + κ * (a.z * b.z) = a.dot b := rfl
  generalize a.dot b = t at *
  have sum : (a.x - t * b.x) ^ 2 + (a.y - t * b.y) ^ 2 + κ * (a.z - t * b.z) ^ 2 = 0 := by
    linear_combination ha + t * t * hb - 2 * t * ht - ab
  have h1 := sq_nonneg (a.x - t * b.x); have h2 := sq_nonneg (a.y - t * b.y)
  have h3 := mul_nonneg k (sq_nonneg (a.z - t * b.z))
  have x0 : a.x - t * b.x = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have y0 : a.y - t * b.y = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have z0 : κ * (a.z - t * b.z) = 0 := by
    rcases mul_eq_zero.mp (show κ * (a.z - t * b.z) ^ 2 = 0 by linarith) with h | h
    · exact mul_eq_zero_of_left h _
    · rw [pow_eq_zero_iff two_ne_zero |>.mp h, mul_zero]
  simp only [dot]; linear_combination c.x * x0 + c.y * y0 + c.z * z0

theorem par_trans (k : 0 ≤ κ) (a b c : Line κ) (ab : Parallel a b) (bc : Parallel b c) :
    Parallel a c := by
  have h := par_dot k ab c
  rw [Parallel] at *; rw [h]; linear_combination b.dot c * b.dot c * ab + bc

/-- Two lines are parallel if they are not on different sides of being so. -/
theorem npar_cotrans (k : 0 ≤ κ) (a b c : Line κ) (ab : ¬ NotParallel a b)
    (bc : ¬ NotParallel b c) : ¬ NotParallel a c :=
  fun ac => ac (par_trans k a b c (Classical.not_not.mp ab) (Classical.not_not.mp bc))

/-- One that crosses both of two lines. -/
theorem npar_both (k : 0 ≤ κ) (a b : Line κ) : ∃ x, NotParallel x a ∧ NotParallel x b := by
  -- each of the two is parallel to at most one of these three
  have en : ¬ Parallel (east : Line κ) north := by lines
  have es : ¬ Parallel (east : Line κ) steep := by lines
  have ns : ¬ Parallel (north : Line κ) steep := by lines
  have two : ∀ {p q : Line κ}, ¬ Parallel p q → ∀ c, Parallel p c → ¬ Parallel q c :=
    fun n c pc qc => n (par_trans k _ c _ pc (par_comm _ _ qc))
  by_cases ea : Parallel east a <;> by_cases eb : Parallel east b
  · exact ⟨north, two en a ea, two en b eb⟩
  · by_cases nb : Parallel north b
    · exact ⟨steep, two es a ea, two ns b nb⟩
    · exact ⟨north, two en a ea, nb⟩
  · by_cases na : Parallel north a
    · exact ⟨steep, two ns a na, two es b eb⟩
    · exact ⟨north, na, two en b eb⟩
  · exact ⟨east, ea, eb⟩

/-- In the Euclidean plane, being parallel or perpendicular is an equivalence. -/
theorem oblique_cotrans (a b c : Line 0) (ab : ¬ Oblique a b) (bc : ¬ Oblique b c) :
    ¬ Oblique a c := by
  have le : ∀ u v : Line 0, u.dot v * u.dot v ≤ 1 := fun u v => by
    have hu := u.unit; have hv := v.unit
    simp only [dot]; nlinarith [sq_nonneg (u.x * v.y - u.y * v.x)]
  have or : ∀ {u v : Line 0}, ¬ Oblique u v → Perpendicular u v ∨ Parallel u v := fun {u v} h => by
    by_cases h0 : u.dot v = 0
    · exact .inl h0
    · exact .inr (le_antisymm (le u v) (not_lt.mp fun l => h ⟨h0, l⟩))
  rintro ⟨h0, h1⟩
  rcases or ab with p | p
  · rcases or bc with q | q
    · -- two right angles make a parallel
      have ha := a.unit; have hb := b.unit; have hc := c.unit
      simp only [Perpendicular, dot, zero_mul, add_zero] at *
      have : (a.x * c.x + a.y * c.y) * (a.x * c.x + a.y * c.y) = 1 := by
        have e : a.x * c.y - a.y * c.x = 0 := by
          linear_combination (a.y * c.x - a.x * c.y) * hb + (b.x * c.y - b.y * c.x) * p + (a.x * b.y - a.y * b.x) * q
        linear_combination (c.x * c.x + c.y * c.y) * ha + hc - (a.x * c.y - a.y * c.x) * e
      linarith
    · have := par_dot le_rfl (par_comm _ _ q) a
      rw [dot_comm c a, dot_comm b a, show a.dot b = 0 from p, mul_zero] at this
      exact h0 this
  · have := par_dot le_rfl p c
    rw [Parallel] at p
    rcases or bc with q | q
    · rw [show b.dot c = 0 from q, mul_zero] at this; exact h0 this
    · rw [Parallel] at q
      have : a.dot c * a.dot c = 1 := by rw [this]; linear_combination b.dot c * b.dot c * p + q
      linarith

/-- In the Euclidean plane, what is at a right angle to one of two parallels is to the other. -/
theorem perp_difunctional (a b c d : Line 0) (ab : Perpendicular a b) (cb : Perpendicular c b)
    (cd : Perpendicular c d) : Perpendicular a d := by
  have hb := b.unit; have hc := c.unit
  simp only [Perpendicular, dot, zero_mul, add_zero] at *
  have size : (c.x * b.y - c.y * b.x) * (c.x * b.y - c.y * b.x) = 1 := by
    linear_combination (c.x * c.x + c.y * c.y) * hb + hc - (c.x * b.x + c.y * b.y) * cb
  have : (c.x * b.y - c.y * b.x) * (a.x * d.x + a.y * d.y) = 0 := by
    linear_combination -((c.x * b.y - c.y * b.x) * (a.x * d.x + a.y * d.y) - (a.x * b.y - a.y * b.x) * (c.x * d.x + c.y * d.y)) * hb
      + (c.x * b.y - c.y * b.x) * (b.x * d.x + b.y * d.y) * ab - (a.x * b.y - a.y * b.x) * (b.x * d.x + b.y * d.y) * cb
      + (a.x * b.y - a.y * b.x) * cd
  exact (mul_eq_zero.mp this).resolve_left fun z => by rw [z, zero_mul] at size; exact zero_ne_one size

/-! ### The elliptic plane -/

/-- Without a direction, a line of the elliptic plane is parallel to itself only. -/
theorem elliptic_par (a b : Line 1) (h : Parallel a b) : a = b ∨ a = b.reverse := by
  have ha := a.unit; have hb := b.unit
  rw [Parallel] at h
  have ht : a.x * b.x + a.y * b.y + 1 * (a.z * b.z) = a.dot b := rfl
  generalize a.dot b = t at *
  have sum : (a.x - t * b.x) ^ 2 + (a.y - t * b.y) ^ 2 + (a.z - t * b.z) ^ 2 = 0 := by
    linear_combination ha + t * t * hb - 2 * t * ht - h
  have x0 : a.x - t * b.x = 0 := pow_eq_zero_iff two_ne_zero |>.mp
    (by nlinarith [sq_nonneg (a.x - t * b.x), sq_nonneg (a.y - t * b.y), sq_nonneg (a.z - t * b.z)])
  have y0 : a.y - t * b.y = 0 := pow_eq_zero_iff two_ne_zero |>.mp
    (by nlinarith [sq_nonneg (a.x - t * b.x), sq_nonneg (a.y - t * b.y), sq_nonneg (a.z - t * b.z)])
  have z0 : a.z - t * b.z = 0 := pow_eq_zero_iff two_ne_zero |>.mp
    (by nlinarith [sq_nonneg (a.x - t * b.x), sq_nonneg (a.y - t * b.y), sq_nonneg (a.z - t * b.z)])
  rcases mul_self_eq_one_iff.mp h with e | e <;> subst e
  · exact .inl (Line.ext (by linarith) (by linarith) (by linarith))
  · exact .inr (Line.ext (by simp only [reverse]; linarith) (by simp only [reverse]; linarith)
      (by simp only [reverse]; linarith))

theorem elliptic_eq (a b : Undirected 1) (h : Undirected.rel Parallel a b) : a = b := by
  obtain ⟨u, v, rfl, rfl, p⟩ := h
  rcases elliptic_par u v p with e | e
  · rw [e]
  · rw [e]; exact (Quot.sound (r := fun a b : Line 1 => b = a.reverse) rfl).symm
theorem elliptic_ne (a b : Undirected 1) (h : a ≠ b) : Undirected.rel NotParallel a b := by
  obtain ⟨u, rfl⟩ := Quot.exists_rep a; obtain ⟨v, rfl⟩ := Quot.exists_rep b
  exact ⟨u, v, rfl, rfl, fun p => h (elliptic_eq _ _ ⟨u, v, rfl, rfl, p⟩)⟩

/-- Any two lines of the elliptic plane have a common perpendicular. -/
theorem elliptic_perp_both (a b : Line 1) : ∃ x, Perpendicular x a ∧ Perpendicular x b := by
  by_cases h : Parallel a b
  · obtain ⟨x, hx⟩ := perp_exists a
    refine ⟨x, perp_comm _ _ hx, ?_⟩
    have := par_dot zero_le_one (par_comm _ _ h) x
    rw [Perpendicular] at hx; rw [Perpendicular, dot_comm, this, hx, mul_zero]
  · have ha := a.unit; have hb := b.unit
    have ht : a.x * b.x + a.y * b.y + 1 * (a.z * b.z) = a.dot b := rfl
    rw [Parallel] at h
    have size : (a.y * b.z - a.z * b.y) ^ 2 + (a.z * b.x - a.x * b.z) ^ 2 + (a.x * b.y - a.y * b.x) ^ 2
        = 1 - a.dot b * a.dot b := by
      linear_combination (b.x * b.x + b.y * b.y + b.z * b.z) * ha + hb - (a.dot b + a.x * b.x + a.y * b.y + a.z * b.z) * ht
    obtain ⟨r, hr, r0⟩ := exists_root (s := 1 - a.dot b * a.dot b) (lt_of_le_of_ne
      (by rw [← size]; positivity) fun e => h (by linarith))
    refine ⟨⟨(a.y * b.z - a.z * b.y) / r, (a.z * b.x - a.x * b.z) / r, (a.x * b.y - a.y * b.x) / r, ?_⟩, ?_, ?_⟩
    · field_simp; linear_combination size - hr
    · simp only [Perpendicular, dot]; field_simp; ring
    · simp only [Perpendicular, dot]; field_simp; ring

/-! ### Many lines -/

/-- Infinitely many lines through a point: none is parallel to another. -/
def fan (n : ℕ) : Line κ := flat ((1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2)) (2 * n / (1 + (n : ℝ) ^ 2)) (by
  have : (1 : ℝ) + (n : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp; ring)
theorem fan_npar (i j : ℕ) (h : i < j) : ¬ Parallel (fan i : Line κ) (fan j) := by
  intro p
  have hi : (1 : ℝ) + (i : ℝ) ^ 2 ≠ 0 := by positivity
  have hj : (1 : ℝ) + (j : ℝ) ^ 2 ≠ 0 := by positivity
  simp only [Parallel, dot, fan, flat, mul_zero, add_zero] at p
  field_simp at p
  have h1 : ((i : ℝ) - j) ^ 2 * (1 + (i : ℝ) * j) ^ 2 = 0 := by linear_combination -(1/4) * p
  have h2 : (0 : ℝ) < 1 + (i : ℝ) * j := by positivity
  have h3 : (i : ℝ) - j ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne h.ne)
  exact (mul_ne_zero (pow_ne_zero 2 h3) (pow_ne_zero 2 h2.ne')) h1

/-- Infinitely many lines that share a perpendicular: all are ultraparallel. -/
def row (n : ℕ) : Line (-1) :=
  ⟨((n + 1 : ℝ) + 1 / (n + 1)) / 2, 0, ((n + 1 : ℝ) - 1 / (n + 1)) / 2, by
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring⟩
theorem row_ultra (i j : ℕ) (h : i < j) : ¬ NotUltraparallel (row i) (row j) := by
  refine fun n => n ?_
  have hi : (0 : ℝ) < i + 1 := by positivity
  have hj : (0 : ℝ) < j + 1 := by positivity
  have hij : (i : ℝ) + 1 ≠ j + 1 := fun e => h.ne (Nat.cast_injective (by linarith : (i : ℝ) = j))
  have e : (row i).dot (row j) = 1 + ((i : ℝ) + 1 - (j + 1)) ^ 2 / (2 * (i + 1) * (j + 1)) := by
    simp only [dot, row]; field_simp; ring
  have : 0 < ((i : ℝ) + 1 - (j + 1)) ^ 2 / (2 * (i + 1) * (j + 1)) :=
    div_pos (by have := sub_ne_zero.mpr hij; positivity) (by positivity)
  rw [Ultraparallel, e]; nlinarith

end
end Odbas.Lines
