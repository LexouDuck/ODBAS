import Mathlib.Analysis.Real.Sqrt
import Odbas.Octonions
import Odbas.OpenInterval
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.UnitInterval
import Odbas.UnitOctonions

/-! The symmetries of operations on real numbers, and on the numbers made of them. -/

namespace Odbas.Symmetries

/-! ### From 0 to 1, where squares and square roots undo each other -/

section
open UnitInterval
noncomputable def sq (a : I) : I := ⟨a.1 ^ 2, sq_nonneg _, pow_le_one₀ a.2.1 a.2.2⟩
noncomputable def rt (a : I) : I := ⟨√a.1, Real.sqrt_nonneg _, Real.sqrt_le_one.mpr a.2.2⟩
theorem rt_sq (a : I) : rt (sq a) = a := Subtype.ext (Real.sqrt_sq a.2.1)
theorem sq_rt (a : I) : sq (rt a) = a := Subtype.ext (Real.sq_sqrt a.2.1)
theorem sq_le {a b : I} : (sq a).1 ≤ (sq b).1 ↔ a.1 ≤ b.1 := pow_le_pow_iff_left₀ a.2.1 b.2.1 two_ne_zero
theorem sq_ne : sq half ≠ half := fun h => by have h := congrArg Subtype.val h; norm_num [sq, half] at h
theorem squares {op : I → I → I} (h : ∀ a b, sq (op a b) = op (sq a) (sq b)) : ¬ Binary.Rigid op := not_rigid_pair sq rt rt_sq sq_rt h sq_ne
theorem unit_min : ¬ Binary.Rigid (min : I → I → I) := squares fun a b => by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (show sq a ≤ sq b from sq_le.mpr h)]
  · rw [min_eq_right h, min_eq_right (show sq b ≤ sq a from sq_le.mpr h)]
theorem unit_max : ¬ Binary.Rigid (max : I → I → I) := squares fun a b => by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (show sq a ≤ sq b from sq_le.mpr h)]
  · rw [max_eq_left h, max_eq_left (show sq b ≤ sq a from sq_le.mpr h)]
theorem unit_mul {op : I → I → I} (m : ∀ a b, (op a b).1 = a.1 * b.1) : ¬ Binary.Rigid op := squares fun a b => Subtype.ext (by
  rw [m]; show (op a b).1 ^ 2 = a.1 ^ 2 * b.1 ^ 2; rw [m, mul_pow])
theorem unit_godel : ¬ Binary.Rigid godel := squares fun a b => by
  unfold godel
  by_cases h : a.1 ≤ b.1
  · rw [if_pos h, if_pos (sq_le.mpr h)]; exact Subtype.ext (one_pow 2)
  · rw [if_neg h, if_neg (fun k => h (sq_le.mp k))]
theorem unit_goguen : ¬ Binary.Rigid goguen := squares fun a b => by
  unfold goguen
  by_cases h : a.1 ≤ b.1
  · rw [dif_pos h, dif_pos (sq_le.mpr h)]; exact Subtype.ext (one_pow 2)
  · rw [dif_neg h, dif_neg (fun k => h (sq_le.mp k))]; exact Subtype.ext (div_pow _ _ 2)
theorem unit_geometric : ¬ Binary.Rigid geometricMean := squares fun a b => Subtype.ext (by
  show √(a.1 * b.1) ^ 2 = √(a.1 ^ 2 * b.1 ^ 2)
  rw [← mul_pow, Real.sqrt_sq (mul_nonneg a.2.1 b.2.1), Real.sq_sqrt (mul_nonneg a.2.1 b.2.1)])
/-- 1/x − 1 is twice as much. -/
theorem unit_harmonic : ¬ Binary.Rigid harmonicMean := by
  have p (a : I) : 0 < 2 - a.1 := by linarith [a.2.2]
  have q (a : I) : 0 < 1 + a.1 := by linarith [a.2.1]
  refine not_rigid_pair (fun a => ⟨a.1 / (2 - a.1), div_nonneg a.2.1 (p a).le, by rw [div_le_one (p a)]; linarith [a.2.2]⟩)
    (fun a => ⟨2 * a.1 / (1 + a.1), div_nonneg (by linarith [a.2.1]) (q a).le, by rw [div_le_one (q a)]; linarith [a.2.2]⟩)
    (fun a => Subtype.ext ?_) (fun a => Subtype.ext ?_) (fun a b => Subtype.ext ?_) (a := half) fun h => by
      have h := congrArg Subtype.val h; norm_num [half] at h
  · have := (p a).ne'
    show 2 * (a.1 / (2 - a.1)) / (1 + a.1 / (2 - a.1)) = a.1
    have : 1 + a.1 / (2 - a.1) = 2 / (2 - a.1) := by field_simp; ring
    rw [this]; field_simp
  · have := (q a).ne'
    show 2 * a.1 / (1 + a.1) / (2 - 2 * a.1 / (1 + a.1)) = a.1
    have : 2 - 2 * a.1 / (1 + a.1) = 2 / (1 + a.1) := by field_simp; ring
    rw [this]; field_simp
  · show 2 * a.1 * b.1 / (a.1 + b.1) / (2 - 2 * a.1 * b.1 / (a.1 + b.1)) =
      2 * (a.1 / (2 - a.1)) * (b.1 / (2 - b.1)) / (a.1 / (2 - a.1) + b.1 / (2 - b.1))
    by_cases z : a.1 + b.1 = 0
    · have ha : a.1 = 0 := by linarith [a.2.1, b.2.1]
      have hb : b.1 = 0 := by linarith [a.2.1, b.2.1]
      simp [ha, hb]
    have s : 0 < a.1 + b.1 := lt_of_le_of_ne (add_nonneg a.2.1 b.2.1) (Ne.symm z)
    have pa := p a; have pb := p b
    have n : 0 < a.1 * (2 - b.1) + b.1 * (2 - a.1) := by
      rcases eq_or_lt_of_le a.2.1 with h | h
      · rw [← h] at s ⊢; nlinarith
      · nlinarith [mul_pos h pb, mul_nonneg b.2.1 pa.le]
    have e : 2 - 2 * a.1 * b.1 / (a.1 + b.1) = (a.1 * (2 - b.1) + b.1 * (2 - a.1)) / (a.1 + b.1) := by field_simp; ring
    have f : a.1 / (2 - a.1) + b.1 / (2 - b.1) = (a.1 * (2 - b.1) + b.1 * (2 - a.1)) / ((2 - a.1) * (2 - b.1)) := by field_simp
    rw [e, f]; field_simp
/-- The same on 1 − x. -/
theorem unit_probOr : ¬ Binary.Rigid probOr := by
  refine not_rigid_pair (fun a => not (sq (not a))) (fun a => not (rt (not a))) (fun a => ?_) (fun a => ?_) (fun a b => Subtype.ext ?_) (a := half) fun h => by
    have h := congrArg Subtype.val h; norm_num [sq, half, UnitInterval.not] at h
  · simp only [UnitInterval.not_not, rt_sq]
  · simp only [UnitInterval.not_not, sq_rt]
  · show 1 - (1 - (a.1 + b.1 - a.1 * b.1)) ^ 2 = 1 - (1 - a.1) ^ 2 + (1 - (1 - b.1) ^ 2) - (1 - (1 - a.1) ^ 2) * (1 - (1 - b.1) ^ 2)
    ring

/-! ### From −1 to 1, with the sign left aside -/

private theorem sign_mul (x y : ℝ) : x * y * |x * y| = x * |x| * (y * |y|) := by rw [abs_mul]; ring
private noncomputable def back (x : ℝ) : ℝ := if 0 ≤ x then √x else -√(-x)
private theorem back_sign (x : ℝ) : back (x * |x|) = x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, back, if_pos (mul_self_nonneg x), Real.sqrt_mul_self h]
  · rw [abs_of_nonpos h, back]
    rcases eq_or_lt_of_le h with rfl | l
    · simp
    · rw [if_neg (by nlinarith), show -(x * -x) = -x * -x by ring, Real.sqrt_mul_self (by linarith), neg_neg]
private theorem sign_back (x : ℝ) : back x * |back x| = x := by
  unfold back
  split_ifs with h
  · rw [abs_of_nonneg (Real.sqrt_nonneg x), Real.mul_self_sqrt h]
  · have : 0 ≤ -x := by linarith
    rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), neg_mul, Real.mul_self_sqrt this, neg_neg]
private theorem sign_abs (x : ℝ) : abs (x * |x|) = |x| ^ 2 := by rw [abs_mul, abs_abs, _root_.sq]
private theorem back_abs (x : ℝ) : |back x| = √|x| := by
  have := congrArg abs (sign_back x); rw [sign_abs] at this
  rw [← this, Real.sqrt_sq (abs_nonneg _)]
theorem closed_mul {op : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}} (m : ∀ a b, (op a b).1 = a.1 * b.1) :
    ¬ Binary.Rigid op :=
  not_rigid_pair (fun a => ⟨a.1 * |a.1|, abs_le.mp (by rw [sign_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr a.2))⟩)
    (fun a => ⟨back a.1, abs_le.mp (by rw [back_abs]; exact Real.sqrt_le_one.mpr (abs_le.mpr a.2))⟩)
    (fun a => Subtype.ext (back_sign _)) (fun a => Subtype.ext (sign_back _)) (fun a b => Subtype.ext (by
      refine Eq.trans ?_ (m _ _).symm
      show (op a b).1 * |(op a b).1| = a.1 * |a.1| * (b.1 * |b.1|); rw [m, sign_mul])) (a := ⟨1 / 2, by norm_num⟩) fun h => by
      have h := congrArg Subtype.val h; norm_num at h
theorem open_mul : ¬ Binary.Rigid OpenInterval.mul :=
  not_rigid_pair (fun a => ⟨a.1 * |a.1|, abs_lt.mp (by rw [sign_abs]; exact pow_lt_one₀ (abs_nonneg _) (abs_lt.mpr a.2) two_ne_zero)⟩)
    (fun a => ⟨back a.1, abs_lt.mp (by rw [back_abs, Real.sqrt_lt' one_pos, one_pow]; exact abs_lt.mpr a.2)⟩)
    (fun a => Subtype.ext (back_sign _)) (fun a => Subtype.ext (sign_back _)) (fun a b => Subtype.ext (sign_mul _ _))
    (a := ⟨1 / 2, by norm_num⟩) fun h => by have h := congrArg Subtype.val h; norm_num at h
/-- 1 − 2x goes from −1 to 1, and is multiplied. -/
theorem unit_probXor : ¬ Binary.Rigid probXor := by
  have size (a : I) : |1 - 2 * a.1| ≤ 1 := abs_le.mpr ⟨by linarith [a.2.2], by linarith [a.2.1]⟩
  have half_of (y : ℝ) (h : |y| ≤ 1) : 0 ≤ (1 - y) / 2 ∧ (1 - y) / 2 ≤ 1 := by have := abs_le.mp h; constructor <;> linarith [this.1, this.2]
  have e (y : ℝ) : 1 - 2 * ((1 - y) / 2) = y := by ring
  refine not_rigid_pair (fun a => ⟨(1 - (1 - 2 * a.1) * |1 - 2 * a.1|) / 2, half_of _ (by rw [sign_abs]; exact pow_le_one₀ (abs_nonneg _) (size a))⟩)
    (fun a => ⟨(1 - back (1 - 2 * a.1)) / 2, half_of _ (by rw [back_abs]; exact Real.sqrt_le_one.mpr (size a))⟩)
    (fun a => Subtype.ext ?_) (fun a => Subtype.ext ?_) (fun a b => Subtype.ext ?_) (a := ⟨1 / 4, by norm_num⟩) fun h => by
      have h := congrArg Subtype.val h; norm_num [abs_of_pos] at h
  · show (1 - back (1 - 2 * ((1 - _) / 2))) / 2 = a.1; rw [e, back_sign]; ring
  · show (1 - (1 - 2 * ((1 - _) / 2)) * |1 - 2 * ((1 - _) / 2)|) / 2 = a.1; rw [e, sign_back]; ring
  · show (1 - (1 - 2 * (a.1 + b.1 - 2 * a.1 * b.1)) * |1 - 2 * (a.1 + b.1 - 2 * a.1 * b.1)|) / 2 =
      (1 - (1 - 2 * a.1) * |1 - 2 * a.1|) / 2 + (1 - (1 - 2 * b.1) * |1 - 2 * b.1|) / 2 -
        2 * ((1 - (1 - 2 * a.1) * |1 - 2 * a.1|) / 2) * ((1 - (1 - 2 * b.1) * |1 - 2 * b.1|) / 2)
    rw [show 1 - 2 * (a.1 + b.1 - 2 * a.1 * b.1) = (1 - 2 * a.1) * (1 - 2 * b.1) by ring, sign_mul]; ring

/-! ### Where the numbers from 0 to 1 cannot move: what keeps the sums can only be the identity -/

theorem unit_sums {f g : I → I} (forth : ∀ a, f (g a) = a) (add : ∀ a b c : I, a.1 + b.1 = c.1 → (f a).1 + (f b).1 = (f c).1) (a : I) :
    f a = a := by
  have mono (a b : I) (h : a.1 ≤ b.1) : (f a).1 ≤ (f b).1 := by
    have := add a ⟨b.1 - a.1, by linarith, by linarith [a.2.1, b.2.2]⟩ b (by show a.1 + (b.1 - a.1) = b.1; ring)
    linarith [(f ⟨b.1 - a.1, by linarith, by linarith [a.2.1, b.2.2]⟩).2.1]
  have one : (f UnitInterval.one).1 = 1 := by
    have := mono (g UnitInterval.one) UnitInterval.one (g UnitInterval.one).2.2
    rw [forth] at this; exact le_antisymm (f _).2.2 this
  -- the numbers j / n
  have shares (n : ℕ) (n0 : 0 < n) (j : ℕ) (h : j ≤ n) : (f ⟨j / n, by positivity, by rw [div_le_one (by positivity)]; exact_mod_cast h⟩).1 = j / n := by
    have np : (0 : ℝ) < n := Nat.cast_pos.mpr n0
    have b (j : ℕ) (h : j ≤ n) : 0 ≤ (j / n : ℝ) ∧ (j / n : ℝ) ≤ 1 := ⟨by positivity, by rw [div_le_one np]; exact_mod_cast h⟩
    have all : ∀ j (h : j ≤ n), (f ⟨j / n, b j h⟩).1 = j * (f ⟨(1 : ℕ) / n, b 1 n0⟩).1 := fun j => by
      induction j with
      | zero =>
        intro h
        have := add ⟨(0 : ℕ) / n, b 0 h⟩ ⟨(0 : ℕ) / n, b 0 h⟩ ⟨(0 : ℕ) / n, b 0 h⟩ (by simp)
        push_cast at this ⊢; linarith
      | succ j ih =>
        intro h
        have := add ⟨j / n, b j (by omega)⟩ ⟨(1 : ℕ) / n, b 1 n0⟩ ⟨(j + 1 : ℕ) / n, b (j + 1) h⟩ (by push_cast; ring)
        rw [← this, ih (by omega)]; push_cast; ring
    have last := all n le_rfl
    rw [show (⟨n / n, b n le_rfl⟩ : I) = UnitInterval.one from Subtype.ext (div_self np.ne'), one] at last
    rw [all j h, eq_div_iff np.ne']
    linear_combination -(j : ℝ) * last
  refine Subtype.ext (le_antisymm ?_ ?_) <;> by_contra l <;> rw [not_le] at l
  · obtain ⟨q, q1, q2⟩ := exists_rat_btwn l
    have q0 : 0 ≤ q := by exact_mod_cast (a.2.1.trans_lt q1).le
    have e : (q : ℝ) = (q.num.toNat : ℝ) / q.den := by
      have : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr q0)
      have : ((q.num.toNat : ℤ) : ℝ) = q.num := by rw [this]
      rw [Rat.cast_def]; push_cast at this; rw [this]
    have le : q.num.toNat ≤ q.den := by
      have : (q : ℝ) ≤ 1 := q2.le.trans (f a).2.2
      rw [e, div_le_one (Nat.cast_pos.mpr q.den_pos)] at this; exact_mod_cast this
    have qb : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 := ⟨by exact_mod_cast q0, q2.le.trans (f a).2.2⟩
    have s : (f ⟨q, qb⟩).1 = q := by have := shares _ q.den_pos _ le; simpa only [← e] using this
    have := mono a ⟨q, qb⟩ q1.le
    rw [s] at this; linarith
  · obtain ⟨q, q1, q2⟩ := exists_rat_btwn l
    have q0 : 0 ≤ q := by exact_mod_cast ((f a).2.1.trans_lt q1).le
    have e : (q : ℝ) = (q.num.toNat : ℝ) / q.den := by
      have : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr q0)
      have : ((q.num.toNat : ℤ) : ℝ) = q.num := by rw [this]
      rw [Rat.cast_def]; push_cast at this; rw [this]
    have le : q.num.toNat ≤ q.den := by
      have : (q : ℝ) ≤ 1 := q2.le.trans a.2.2
      rw [e, div_le_one (Nat.cast_pos.mpr q.den_pos)] at this; exact_mod_cast this
    have qb : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 := ⟨by exact_mod_cast q0, q2.le.trans a.2.2⟩
    have s : (f ⟨q, qb⟩).1 = q := by have := shares _ q.den_pos _ le; simpa only [← e] using this
    have := mono ⟨q, qb⟩ a q2.le
    rw [s] at this; linarith
theorem unit_add : Partial.Rigid (fun a b c => a.1 + b.1 = c.1 : I → I → I → Prop) := fun _ _ _ k h => unit_sums k fun a b c e => (h a b c).mp e
theorem unit_or : Binary.Rigid strongOr := fun f g b k h => by
  have moh (x y : I) : g (strongOr x y) = strongOr (g x) (g y) := by
    have := h (g x) (g y); rw [k, k] at this; rw [← this, b]
  have mono (x y : I) (l : x.1 ≤ y.1) : (f x).1 ≤ (f y).1 := by
    have e : strongOr x ⟨y.1 - x.1, by linarith, by linarith [x.2.1, y.2.2]⟩ = y := Subtype.ext (by
      show min (x.1 + (y.1 - x.1)) 1 = y.1; rw [add_sub_cancel, min_eq_left y.2.2])
    have := congrArg Subtype.val (h x ⟨y.1 - x.1, by linarith, by linarith [x.2.1, y.2.2]⟩)
    rw [e] at this; rw [this]
    exact le_min (by linarith [(f ⟨y.1 - x.1, by linarith, by linarith [x.2.1, y.2.2]⟩).2.1]) (f x).2.2
  have one : f UnitInterval.one = UnitInterval.one := by
    have := mono (g UnitInterval.one) UnitInterval.one (g _).2.2
    rw [k] at this; exact Subtype.ext (le_antisymm (f _).2.2 this)
  refine unit_sums k fun x y c e => ?_
  have s : strongOr x y = c := Subtype.ext (by show min (x.1 + y.1) 1 = c.1; rw [e, min_eq_left c.2.2])
  have t := congrArg Subtype.val (h x y)
  rw [s] at t
  have t : (f c).1 = min ((f x).1 + (f y).1) 1 := t
  by_contra n
  have big : 1 < (f x).1 + (f y).1 := by
    by_contra m; rw [min_eq_left (not_lt.mp m)] at t; exact n t.symm
  -- then a bit less than f y would already be enough
  have z : 0 ≤ 1 - (f x).1 ∧ 1 - (f x).1 ≤ 1 := ⟨by linarith [(f x).2.2], by linarith [(f x).2.1]⟩
  have u := moh (f x) ⟨1 - (f x).1, z⟩
  rw [show strongOr (f x) ⟨1 - (f x).1, z⟩ = UnitInterval.one from Subtype.ext (by show min ((f x).1 + (1 - (f x).1)) 1 = 1; rw [add_sub_cancel, min_self]),
    b, show g UnitInterval.one = UnitInterval.one by rw [← one, b, one]] at u
  have u : 1 = min (x.1 + (g ⟨1 - (f x).1, z⟩).1) 1 := congrArg Subtype.val u
  have v : 1 ≤ x.1 + (g ⟨1 - (f x).1, z⟩).1 := u.le.trans (min_le_left _ _)
  have w := mono y (g ⟨1 - (f x).1, z⟩) (by linarith [c.2.2])
  rw [k] at w
  have w : (f y).1 ≤ 1 - (f x).1 := w
  linarith
theorem unit_and : Binary.Rigid strongAnd := fun f g b k h a => by
  have dual (x y : I) : strongOr (not x) (not y) = not (strongAnd x y) := Subtype.ext (by
    show min (1 - x.1 + (1 - y.1)) 1 = 1 - max (x.1 + y.1 - 1) 0
    rcases le_total (x.1 + y.1 - 1) 0 with l | l
    · rw [max_eq_right l, min_eq_right (by linarith)]; ring
    · rw [max_eq_left l, min_eq_left (by linarith)]; ring)
  have := unit_or (fun x => not (f (not x))) (fun x => not (g (not x))) (fun x => by simp only [UnitInterval.not_not, b]) (fun x => by simp only [UnitInterval.not_not, k])
    (fun x y => by
      have e : not (strongOr x y) = strongAnd (not x) (not y) := by rw [← UnitInterval.not_not (strongAnd _ _), ← dual, UnitInterval.not_not, UnitInterval.not_not]
      show not (f (not (strongOr x y))) = strongOr (not (f (not x))) (not (f (not y)))
      rw [e, h, dual]) (not a)
  rw [UnitInterval.not_not] at this
  have := congrArg UnitInterval.not this; rwa [UnitInterval.not_not, UnitInterval.not_not] at this
theorem unit_imp : Binary.Rigid lukasiewicz := fun f g b k h => by
  have one : f UnitInterval.one = UnitInterval.one := by
    have self (x : I) : lukasiewicz x x = UnitInterval.one := Subtype.ext (by show min (1 - x.1 + x.1) 1 = 1; norm_num)
    have := h UnitInterval.zero UnitInterval.zero; rwa [self, self] at this
  have zero : f UnitInterval.zero = UnitInterval.zero := by
    -- 0 implies everything
    have all (x : I) : lukasiewicz UnitInterval.zero x = UnitInterval.one := Subtype.ext (by
      show min (1 - 0 + x.1) 1 = 1; exact min_eq_right (by linarith [x.2.1]))
    have := h UnitInterval.zero (g UnitInterval.zero)
    rw [all, one, k] at this
    have t : 1 = min (1 - (f UnitInterval.zero).1 + 0) 1 := congrArg Subtype.val this
    have t := t.le.trans (min_le_left _ _)
    exact Subtype.ext (le_antisymm (by show _ ≤ (0 : ℝ); linarith) (f _).2.1)
  have neg (x : I) : lukasiewicz x UnitInterval.zero = not x := Subtype.ext (by
    show min (1 - x.1 + 0) 1 = 1 - x.1; rw [add_zero, min_eq_left (by linarith [x.2.1])])
  have fneg (x : I) : f (not x) = not (f x) := by rw [← neg, h, zero, neg]
  have or (x y : I) : strongOr x y = lukasiewicz (not x) y := Subtype.ext (by
    show min (x.1 + y.1) 1 = min (1 - (1 - x.1) + y.1) 1; rw [sub_sub_cancel])
  exact unit_or f g b k fun x y => by rw [or, h, fneg, or]
theorem unit_distance : Binary.Rigid distance := fun f g l k h => by
  have z : (f UnitInterval.zero).1 = 0 := by
    have : distance UnitInterval.zero UnitInterval.zero = UnitInterval.zero := Subtype.ext (by show |(0 : ℝ) - 0| = 0; simp)
    have t := congrArg Subtype.val (h UnitInterval.zero UnitInterval.zero)
    rw [this] at t
    have t : (f UnitInterval.zero).1 = |(f UnitInterval.zero).1 - (f UnitInterval.zero).1| := t
    rwa [sub_self, abs_zero] at t
  refine unit_sums k fun a b c e => ?_
  have one : distance c b = a := Subtype.ext (by show |c.1 - b.1| = a.1; rw [← e, add_sub_cancel_right, abs_of_nonneg a.2.1])
  have two : distance c a = b := Subtype.ext (by show |c.1 - a.1| = b.1; rw [← e, add_sub_cancel_left, abs_of_nonneg b.2.1])
  have s := congrArg Subtype.val (h c b); rw [one] at s
  have t := congrArg Subtype.val (h c a); rw [two] at t
  have s : (f a).1 = |(f c).1 - (f b).1| := s
  have t : (f b).1 = |(f c).1 - (f a).1| := t
  have pa := (f a).2.1; have pb := (f b).2.1; have pc := (f c).2.1
  by_cases c0 : (f c).1 = 0
  · have c0 : c = UnitInterval.zero := by rw [← l c, show f c = f UnitInterval.zero from Subtype.ext (c0.trans z.symm), l]
    have c1 : c.1 = 0 := congrArg Subtype.val c0
    have a0 : a = UnitInterval.zero := Subtype.ext (by show a.1 = 0; linarith [a.2.1, b.2.1])
    have b0 : b = UnitInterval.zero := Subtype.ext (by show b.1 = 0; linarith [a.2.1, b.2.1])
    rw [a0, b0, c0, z, add_zero]
  have pc : 0 < (f c).1 := lt_of_le_of_ne pc (Ne.symm c0)
  rcases abs_cases ((f c).1 - (f b).1) with ⟨u, _⟩ | ⟨u, _⟩ <;> rcases abs_cases ((f c).1 - (f a).1) with ⟨v, _⟩ | ⟨v, _⟩ <;>
    rw [u] at s <;> rw [v] at t <;> linarith
end

/-! ### Octonions and sedenions: the second half can change its sign -/

section
open Hypercomplex
variable {B : Type*} [Hypercomplex B]
def half_turn (a : Pairs B) : Pairs B := ⟨a.1, -a.2⟩
theorem half_back (a : Pairs B) : half_turn (half_turn a) = a := by ext <;> simp [half_turn]
theorem half_mul (a b : Pairs B) : half_turn (a * b) = half_turn a * half_turn b := by ext <;> simp [half_turn, add_comm]
theorem half_size (a : Pairs B) : normSq (half_turn a) = normSq a := by
  show normSq a.1 + normSq (-a.2) = normSq a.1 + normSq a.2
  have : normSq (-a.2) = normSq a.2 := by
    refine real_injective (A := B) ?_
    rw [← mul_star, ← mul_star, star_neg, neg_mul_neg]
  rw [this]
theorem half_inv (a : Pairs B) : half_turn a⁻¹ = (half_turn a)⁻¹ := by
  rw [Hypercomplex.inv_eq, Hypercomplex.inv_eq, half_size]; ext <;> simp [half_turn]
theorem half_ne {a : Pairs B} (h : a ≠ 0) : half_turn a ≠ 0 := fun e => h (by rw [← half_back a, e]; ext <;> simp [half_turn])
theorem half_moves : half_turn (⟨0, 1⟩ : Pairs B) ≠ ⟨0, 1⟩ := fun h => by
  have h : -(1 : B) = 1 := congrArg Pairs.snd h
  have : (1 : B) + 1 = 0 := eq_neg_iff_add_eq_zero.mp h.symm
  have t : (2 : ℝ) • (1 : B) = 0 := by rw [two_smul, this]
  exact (smul_ne_zero two_ne_zero one_ne_zero) t
theorem pairs_mul : ¬ Binary.Rigid ((· * ·) : Pairs B → Pairs B → Pairs B) := not_rigid half_turn half_back half_mul half_moves
theorem pairs_right : ¬ Partial.Rigid (fun a b c => b ≠ 0 ∧ a / b = c : Pairs B → Pairs B → Pairs B → Prop) :=
  not_rigid_part half_turn half_back (fun a b v ⟨n, e⟩ => ⟨half_ne n, by
    rw [← e, Hypercomplex.div_eq, Hypercomplex.div_eq, half_mul, half_inv]⟩) half_moves
theorem pairs_left : ¬ Partial.Rigid (fun a b c => a ≠ 0 ∧ a⁻¹ * b = c : Pairs B → Pairs B → Pairs B → Prop) :=
  not_rigid_part half_turn half_back (fun a b v ⟨n, e⟩ => ⟨half_ne n, by rw [← e, half_mul, half_inv]⟩) half_moves
private theorem second : (⟨0, 1⟩ : Pairs B) ≠ 0 := fun h => one_ne_zero (congrArg Pairs.snd h)
theorem pairs_nonzero : ¬ Partial.Rigid (fun a b c => a.1 * b.1 = c.1 : {a : Pairs B // a ≠ 0} → {a : Pairs B // a ≠ 0} → {a : Pairs B // a ≠ 0} → Prop) :=
  not_rigid_part (fun a => ⟨half_turn a.1, half_ne a.2⟩) (fun a => Subtype.ext (half_back _)) (fun a b v e => by
    show half_turn a.1 * half_turn b.1 = half_turn v.1; rw [← half_mul, e]) (a := ⟨⟨0, 1⟩, second⟩) fun h => half_moves (congrArg Subtype.val h)
theorem octonion_nonzero : ¬ Binary.Rigid (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Octonion // a ≠ 0} → {a : Octonion // a ≠ 0} → {a : Octonion // a ≠ 0}) :=
  not_rigid (fun a => ⟨half_turn a.1, half_ne a.2⟩) (fun a => Subtype.ext (half_back _)) (fun a b => Subtype.ext (half_mul _ _))
    (a := ⟨⟨0, 1⟩, second⟩) fun h => half_moves (congrArg Subtype.val h)
theorem octonion_unit : ¬ Binary.Rigid ((· * ·) : UnitOctonion → UnitOctonion → UnitOctonion) :=
  not_rigid (fun a => ⟨half_turn a.1, (half_size a.1).trans a.2⟩) (fun a => Subtype.ext (half_back _)) (fun a b => Subtype.ext (half_mul _ _))
    (a := ⟨⟨0, 1⟩, by show Quaternion.normSq _ + Quaternion.normSq _ = (1 : ℝ); norm_num [Quaternion.normSq_def']⟩) fun h => half_moves (congrArg Subtype.val h)
end

end Odbas.Symmetries
