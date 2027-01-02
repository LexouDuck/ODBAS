import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.AddCircle.Defs
import Odbas.ComplexRoots
import Odbas.Heisenberg
import Odbas.OpenInterval
import Odbas.Orders
import Odbas.Prufer
import Odbas.Slices
import Odbas.Speeds
import Odbas.Tetration
import Odbas.UnitInterval
import Odbas.UnitOctonions

/-! Where each element is `x ○ x ○ … ○ x` for some `x`, as many times as one wants. -/

namespace Odbas.Radicable
open Binary

/-! ### Operations that are defined everywhere -/

section
variable {S : Type*} {op : S → S → S}
/-- The powers, one after the other. -/
theorem path {n : ℕ} (g : ℕ → S) (h : ∀ k < n, op (g k) (g 0) = g (k + 1)) : power op (g 0) n = g n := by
  induction n with
  | zero => rfl
  | succ n ih => show op (power op (g 0) n) (g 0) = _; rw [ih fun k l => h k (l.trans n.lt_succ_self), h n n.lt_succ_self]
theorem of_path (g : S → ℕ → ℕ → S) (e : ∀ a n, g a n n = a) (h : ∀ a n, ∀ k < n, op (g a n k) (g a n 0) = g a n (k + 1)) :
    Binary.Radicable op := fun a n => ⟨g a n 0, (path (g a n) (h a n)).trans (e a n)⟩
theorem not_square {a : S} (h : ∀ x, op x x ≠ a) : ¬ Binary.Radicable op := fun r => by
  obtain ⟨x, e⟩ := r a 1; exact h x e
end
theorem add {G : Type*} [AddMonoid G] (h : ∀ (n : ℕ) (a : G), ∃ x, (n + 1) • x = a) : Binary.Radicable ((· + ·) : G → G → G) := fun a n => by
  obtain ⟨x, e⟩ := h n a; exact ⟨x, by rw [Orders.power_add, e]⟩
theorem mul {G : Type*} [Monoid G] (h : ∀ (n : ℕ) (a : G), ∃ x, x ^ (n + 1) = a) : Binary.Radicable ((· * ·) : G → G → G) := fun a n => by
  obtain ⟨x, e⟩ := h n a; exact ⟨x, by rw [Orders.power_mul, e]⟩
theorem not_add {G : Type*} [AddMonoid G] (n : ℕ) {a : G} (h : ∀ x : G, (n + 1) • x ≠ a) : ¬ Binary.Radicable ((· + ·) : G → G → G) := fun r => by
  obtain ⟨x, e⟩ := r a n; rw [Orders.power_add] at e; exact h x e
theorem not_mul {G : Type*} [Monoid G] (n : ℕ) {a : G} (h : ∀ x : G, x ^ (n + 1) ≠ a) : ¬ Binary.Radicable ((· * ·) : G → G → G) := fun r => by
  obtain ⟨x, e⟩ := r a n; rw [Orders.power_mul] at e; exact h x e
theorem module {G : Type*} [AddCommGroup G] [Module ℝ G] : Binary.Radicable ((· + ·) : G → G → G) := add fun n a =>
  ⟨((n + 1 : ℕ) : ℝ)⁻¹ • a, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.succ_ne_zero), one_smul]⟩
theorem number {G : Type*} [DivisionRing G] [CharZero G] : Binary.Radicable ((· + ·) : G → G → G) := add fun n a =>
  ⟨((n + 1 : ℕ) : G)⁻¹ * a, by
    rw [nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.succ_ne_zero), one_mul]⟩
theorem semifield {G : Type*} [Semifield G] [CharZero G] : Binary.Radicable ((· + ·) : G → G → G) := add fun n a =>
  ⟨((n + 1 : ℕ) : G)⁻¹ * a, by
    rw [nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.succ_ne_zero), one_mul]⟩
theorem complex : Binary.Radicable ((· * ·) : ℂ → ℂ → ℂ) := mul fun n a => ⟨_, ComplexRoots.root_pow n.succ_ne_zero a⟩
/-- No square is −1. -/
theorem not_minus {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] : ¬ Binary.Radicable ((· * ·) : R → R → R) :=
  not_square (a := -1) fun x h => by
    have h : x * x = -1 := h
    have := mul_self_nonneg x; rw [h] at this
    exact absurd this (not_le.mpr (neg_lt_zero.mpr one_pos))

section
open Hypercomplex
variable {A : Type*} [Hypercomplex A]
theorem power_slice {u : A} (h : u * u = -1) (z : ℂ) (n : ℕ) : power ((· * ·) : A → A → A) (slice u z) n = slice u (z ^ (n + 1)) := by
  induction n with
  | zero => rw [zero_add, pow_one]; rfl
  | succ n ih => show power ((· * ·) : A → A → A) (slice u z) n * slice u z = _; rw [ih, pow_succ z (n + 1), slice_mul h]
/-- Each number is in a copy of ℂ, where it has roots. -/
theorem root {i : A} (hi : i * i = -1) (a : A) (n : ℕ) : ∃ x, power ((· * ·) : A → A → A) x n = a := by
  obtain ⟨u, z, hu, _, rfl⟩ := in_slice hi a
  exact ⟨slice u _, by rw [power_slice hu, ComplexRoots.root_pow n.succ_ne_zero]⟩
theorem hypercomplex {i : A} (hi : i * i = -1) : Binary.Radicable ((· * ·) : A → A → A) := root hi
/-- A part that has the roots of its elements. -/
theorem part {S : Type*} {op : S → S → S} (f : S → A) (inj : Function.Injective f) (same : ∀ a b, f (op a b) = f a * f b)
    {i : A} (hi : i * i = -1) (h : ∀ a x n, power ((· * ·) : A → A → A) x n = f a → ∃ y, f y = x) : Binary.Radicable op := fun a n => by
  obtain ⟨x, e⟩ := root hi (f a) n
  obtain ⟨y, rfl⟩ := h a x n e
  refine ⟨y, inj (Eq.trans ?_ e)⟩
  clear e
  induction n with
  | zero => rfl
  | succ n ih => show f (op (power op y n) y) = power ((· * ·) : A → A → A) (f y) n * f y; rw [same, ih]
end

/-! ### Numbers, and other groups -/

theorem positive {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Binary.Radicable ((· + ·) : {x : K // 0 < x} → {x : K // 0 < x} → {x : K // 0 < x}) :=
  of_path (fun a n k => ⟨(k + 1) * (a.1 / (n + 1)), by have := a.2; positivity⟩)
    (fun a n => Subtype.ext (mul_div_cancel₀ _ (by positivity : (n + 1 : K) ≠ 0)))
    (fun a n k _ => Subtype.ext (by show (k + 1 : K) * (a.1 / (n + 1)) + ((0 : ℕ) + 1) * (a.1 / (n + 1)) = ((k + 1 : ℕ) + 1) * (a.1 / (n + 1)); push_cast; ring))
theorem two_ne (x : ℚ) : x * x ≠ 2 := fun h => irrational_sqrt_two ⟨|x|, by
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
  exact_mod_cast ((abs_mul_abs_self x).trans h).symm⟩
/-- No number has this size. -/
theorem padic (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : x * x ≠ p := fun h => by
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := p.Prime)).ne_zero
  have x0 : x ≠ 0 := fun e => p0 (by rw [← h, e, mul_zero])
  have := Padic.valuation_mul x0 x0
  rw [h, Padic.valuation_natCast, padicValNat_self] at this
  push_cast at this; omega
theorem circle : Binary.Radicable ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) := add fun n a => by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective a
  refine ⟨((r / (n + 1 : ℕ) : ℝ) : AddCircle (2 * Real.pi)), ?_⟩
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr n.succ_ne_zero)]
theorem prufer (p : ℕ) [Fact p.Prime] : Binary.Radicable ((· * ·) : Prufer p → Prufer p → Prufer p) := mul fun n a => by
  have hp : p.Prime := Fact.out
  obtain ⟨j, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd n.succ_ne_zero p hp.ne_one
  have e : n + 1 = p ^ j * m := e
  -- first a root that only needs p, then one that does not need it
  have pj : p ^ j ≠ 0 := pow_ne_zero j hp.ne_zero
  obtain ⟨z, hz⟩ : ∃ z : ℂˣ, z ^ p ^ j = a.1 := by
    have h := ComplexRoots.root_pow pj (a.1 : ℂ)
    have z0 : (a.1 : ℂ) ^ (1 / (p ^ j : ℕ) : ℂ) ≠ 0 := fun q => a.1.ne_zero (by rw [← h, q, zero_pow pj])
    exact ⟨Units.mk0 _ z0, Units.ext h⟩
  obtain ⟨k, hk⟩ := a.2
  have o : z ^ p ^ (j + k) = 1 := by rw [pow_add, pow_mul, hz, hk]
  obtain ⟨l, _, hl⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one o)
  have c : Nat.Coprime m (orderOf z) := by rw [hl]; exact (Nat.Coprime.pow_right l ((hp.coprime_iff_not_dvd.mpr hm).symm))
  obtain ⟨u, hu⟩ := exists_pow_eq_self_of_coprime c
  refine ⟨⟨z ^ u, j + k, by rw [← pow_mul, mul_comm, pow_mul, o, one_pow]⟩, Subtype.ext ?_⟩
  show (z ^ u) ^ (n + 1) = a.1
  rw [e, mul_comm (p ^ j), pow_mul, ← pow_mul z u m, mul_comm u m, pow_mul z m u, hu, hz]
/-- x^x is never that small. -/
theorem power_self {x : ℝ} (h : 0 < x) : x ^ x ≠ 1 / 4 := fun e => by
  have l := Real.one_sub_inv_le_log_of_pos h
  have l : x - 1 ≤ Real.log x * x := by
    have := mul_le_mul_of_nonneg_right l h.le
    rwa [sub_mul, one_mul, inv_mul_cancel₀ h.ne'] at this
  rw [Real.rpow_def_of_pos h] at e
  have a : Real.exp (-1) < 1 / 4 := by rw [← e]; exact Real.exp_lt_exp.mpr (by linarith)
  have b := Real.exp_one_lt_d9
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)] at a
  norm_num at a; linarith
theorem tower_self (n : ℕ) : Tetration.tower n n ≠ 2 := fun h => by
  rcases Nat.lt_or_ge n 2 with l | l
  · interval_cases n <;> exact absurd h (by decide)
  · have := Tetration.ge l (n - 1)
    rw [Nat.sub_add_cancel (by omega), h] at this
    obtain rfl : n = 2 := by omega
    exact absurd h (by decide)
theorem unit_octonion : Binary.Radicable ((· * ·) : UnitOctonion → UnitOctonion → UnitOctonion) := by
  have size (x : Octonion) (n : ℕ) : Hypercomplex.normSq (power ((· * ·) : Octonion → Octonion → Octonion) x n) = Hypercomplex.normSq x ^ (n + 1) := by
    induction n with
    | zero => exact (pow_one _).symm
    | succ n ih => rw [pow_succ, ← ih]; exact Octonion.normSq_mul _ _
  refine part Subtype.val Subtype.val_injective UnitOctonion.mul_val (i := ⟨⟨0, 1, 0, 0⟩, 0⟩) (by ext <;> simp) fun a x n e => ?_
  have h := size x n
  rw [e, a.2] at h
  exact ⟨⟨x, (pow_eq_one_iff_of_nonneg (Hypercomplex.normSq_nonneg x) n.succ_ne_zero).mp h.symm⟩, rfl⟩
theorem units_quaternion : Binary.Radicable ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  part Units.val Units.val_injective Units.val_mul (i := (⟨0, 1, 0, 0⟩ : Quaternion ℝ)) (by ext <;> simp) fun a x n e => by
    have : x ≠ 0 := fun z => a.ne_zero (by rw [← e, z]; exact zero_power n)
    exact ⟨Units.mk0 x this, rfl⟩
where
  zero_power {A : Type} [NonUnitalNonAssocSemiring A] (n : ℕ) : power ((· * ·) : A → A → A) 0 n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact mul_zero _
theorem nonzero_octonion : Binary.Radicable (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Octonion // a ≠ 0} → {a : Octonion // a ≠ 0} → {a : Octonion // a ≠ 0}) :=
  part Subtype.val Subtype.val_injective (fun _ _ => rfl) (i := (⟨⟨0, 1, 0, 0⟩, 0⟩ : Octonion)) (by ext <;> simp) fun a x n e =>
    ⟨⟨x, fun z => a.2 (by rw [← e, z]; exact units_quaternion.zero_power n)⟩, rfl⟩

theorem heisenberg : Binary.Radicable ((· * ·) : Heisenberg → Heisenberg → Heisenberg) := by
  -- the k-th power of (x, y, z) is (kx, ky, kz + k(k−1)/2 xy)
  refine of_path (fun a n k => ⟨(k + 1) * (a.x / (n + 1)), (k + 1) * (a.y / (n + 1)),
    (k + 1) * ((a.z - (n + 1) * n / 2 * (a.x / (n + 1)) * (a.y / (n + 1))) / (n + 1)) + (k + 1) * k / 2 * (a.x / (n + 1)) * (a.y / (n + 1))⟩) (fun a n => ?_) (fun a n k _ => ?_)
  · have : (n + 1 : ℝ) ≠ 0 := by positivity
    ext <;> simp <;> field_simp; ring
  · ext <;> simp <;> ring

/-! ### From 0 to 1, and from −1 to 1 -/

section
open UnitInterval
private theorem pos (n : ℕ) : (0 : ℝ) < n + 1 := by positivity
private theorem upto {n k : ℕ} (h : k ≤ n) : (k + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ h
private theorem share {n k : ℕ} (h : k ≤ n) {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) : 0 ≤ (k + 1) * (a / (n + 1)) ∧ (k + 1) * (a / (n + 1)) ≤ 1 := by
  have p := pos n
  refine ⟨by have := ha.1; positivity, ?_⟩
  rw [mul_div_assoc', div_le_one p]
  nlinarith [upto h, ha.1, ha.2]
theorem strongOr : Binary.Radicable UnitInterval.strongOr := fun a n => by
  let g : ℕ → I := fun k => if h : k ≤ n then ⟨(k + 1) * (a.1 / (n + 1)), share h a.2⟩ else a
  refine ⟨g 0, (path g fun k hk => Subtype.ext ?_).trans ?_⟩
  · simp only [g, dif_pos hk.le, dif_pos (Nat.zero_le n), dif_pos (Nat.succ_le_of_lt hk), UnitInterval.strongOr]
    have := (share (Nat.succ_le_of_lt hk) a.2).2
    push_cast at this ⊢
    rw [min_eq_left (by linarith)]; ring
  · simp only [g, dif_pos le_rfl]; exact Subtype.ext (mul_div_cancel₀ _ (pos n).ne')
theorem strongAnd : Binary.Radicable UnitInterval.strongAnd := fun a n => by
  have b : 0 ≤ 1 - a.1 ∧ 1 - a.1 ≤ 1 := ⟨by linarith [a.2.2], by linarith [a.2.1]⟩
  let g : ℕ → I := fun k => if h : k ≤ n then ⟨1 - (k + 1) * ((1 - a.1) / (n + 1)), by linarith [(share h b).2], by linarith [(share h b).1]⟩ else a
  refine ⟨g 0, (path g fun k hk => Subtype.ext ?_).trans ?_⟩
  · simp only [g, dif_pos hk.le, dif_pos (Nat.zero_le n), dif_pos (Nat.succ_le_of_lt hk), UnitInterval.strongAnd]
    have := (share (Nat.succ_le_of_lt hk) b).2
    push_cast at this ⊢
    rw [max_eq_left (by linarith)]; ring
  · simp only [g, dif_pos le_rfl]; exact Subtype.ext (by show 1 - (n + 1) * ((1 - a.1) / (n + 1)) = a.1; rw [mul_div_cancel₀ _ (pos n).ne']; ring)
private theorem inside {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) (k : ℕ) : 0 ≤ x ^ (k + 1) ∧ x ^ (k + 1) ≤ 1 := ⟨pow_nonneg h.1 _, pow_le_one₀ h.1 h.2⟩
theorem real_root {a : ℝ} (h : 0 ≤ a) (n : ℕ) : ∃ x : ℝ, 0 ≤ x ∧ x ^ (n + 1) = a :=
  ⟨a ^ ((n + 1 : ℕ) : ℝ)⁻¹, Real.rpow_nonneg h _, Real.rpow_inv_natCast_pow h n.succ_ne_zero⟩
private theorem root_inside {a : ℝ} (h : 0 ≤ a ∧ a ≤ 1) (n : ℕ) : ∃ x : ℝ, (0 ≤ x ∧ x ≤ 1) ∧ x ^ (n + 1) = a := by
  obtain ⟨x, p, e⟩ := real_root h.1 n
  exact ⟨x, ⟨p, by by_contra l; have : 1 < x ^ (n + 1) := one_lt_pow₀ (not_le.mp l) n.succ_ne_zero; linarith [h.2]⟩, e⟩
theorem interval_mul {op : I → I → I} (m : ∀ a b, (op a b).1 = a.1 * b.1) : Binary.Radicable op := fun a n => by
  obtain ⟨x, p, e⟩ := root_inside a.2 n
  refine ⟨⟨x ^ (0 + 1), inside p 0⟩, (path (fun k => (⟨x ^ (k + 1), inside p k⟩ : I)) fun k _ => Subtype.ext ?_).trans (Subtype.ext e)⟩
  rw [m]; show x ^ (k + 1) * x ^ (0 + 1) = x ^ (k + 1 + 1); ring
theorem probOr : Binary.Radicable UnitInterval.probOr := fun a n => by
  obtain ⟨x, p, e⟩ := root_inside (a := 1 - a.1) ⟨by linarith [a.2.2], by linarith [a.2.1]⟩ n
  have i (k : ℕ) : 0 ≤ 1 - x ^ (k + 1) ∧ 1 - x ^ (k + 1) ≤ 1 := ⟨by linarith [(inside p k).2], by linarith [(inside p k).1]⟩
  refine ⟨⟨1 - x ^ (0 + 1), i 0⟩, (path (fun k => (⟨1 - x ^ (k + 1), i k⟩ : I)) fun k _ => Subtype.ext ?_).trans (Subtype.ext (by show 1 - x ^ (n + 1) = a.1; rw [e]; ring))⟩
  show 1 - x ^ (k + 1) + (1 - x ^ (0 + 1)) - (1 - x ^ (k + 1)) * (1 - x ^ (0 + 1)) = 1 - x ^ (k + 1 + 1); ring
/-- `1 − 2(a ○ a)` is the square of `1 − 2a`. -/
theorem not_probXor : ¬ Binary.Radicable UnitInterval.probXor := not_square (a := UnitInterval.one) fun x h => by
  have h : x.1 + x.1 - 2 * x.1 * x.1 = 1 := congrArg Subtype.val h
  nlinarith [sq_nonneg (1 - 2 * x.1)]
end

/-- (1 + a) / (1 − a) is multiplied when speeds are added: `w` is the root of it. -/
theorem speed {w : ℝ} (h : 0 < w) (k : ℕ) : -1 < (w ^ (k + 1) - 1) / (w ^ (k + 1) + 1) ∧ (w ^ (k + 1) - 1) / (w ^ (k + 1) + 1) < 1 := by
  have p := pow_pos h (k + 1)
  exact ⟨by rw [lt_div_iff₀ (by positivity)]; linarith, by rw [div_lt_one (by positivity)]; linarith⟩
theorem speed_add {w : ℝ} (h : 0 < w) (k : ℕ) :
    ((w ^ (k + 1) - 1) / (w ^ (k + 1) + 1) + (w ^ (0 + 1) - 1) / (w ^ (0 + 1) + 1)) /
      (1 + (w ^ (k + 1) - 1) / (w ^ (k + 1) + 1) * ((w ^ (0 + 1) - 1) / (w ^ (0 + 1) + 1))) = (w ^ (k + 1 + 1) - 1) / (w ^ (k + 1 + 1) + 1) := by
  have p := pow_pos h (k + 1)
  have a : w ^ (k + 1) + 1 ≠ 0 := by positivity
  have b : w + 1 ≠ 0 := by positivity
  have c : w ^ (k + 1) * w + 1 ≠ 0 := by positivity
  have d : 1 + (w ^ (k + 1) - 1) / (w ^ (k + 1) + 1) * ((w - 1) / (w + 1)) = 2 * (w ^ (k + 1) * w + 1) / ((w ^ (k + 1) + 1) * (w + 1)) := by
    field_simp; ring
  rw [zero_add, pow_one, d, pow_succ w (k + 1), div_eq_div_iff (by positivity) c]
  field_simp; ring
theorem speed_root {a : ℝ} (h : -1 < a ∧ a < 1) (n : ℕ) : ∃ w : ℝ, 0 < w ∧ (w ^ (n + 1) - 1) / (w ^ (n + 1) + 1) = a := by
  have q : 0 < 1 - a := by linarith [h.2]
  have p : 0 < (1 + a) / (1 - a) := div_pos (by linarith [h.1]) q
  obtain ⟨w, hw, e⟩ := real_root p.le n
  refine ⟨w, lt_of_le_of_ne hw fun z => ?_, ?_⟩
  · rw [← z, zero_pow n.succ_ne_zero] at e; exact p.ne e
  · rw [e]; field_simp; ring
theorem open_speeds : Binary.Radicable OpenInterval.addSpeeds := fun a n => by
  obtain ⟨w, p, e⟩ := speed_root a.2 n
  exact ⟨⟨_, speed p 0⟩, (path (fun k => (⟨_, speed p k⟩ : OpenInterval.I)) fun k _ => Subtype.ext (speed_add p k)).trans (Subtype.ext e)⟩

/-! ### Operations that are not defined everywhere -/

namespace Parts
open Odbas.Partial
variable {S : Type*} {op : S → S → S → Prop}
theorem path {n : ℕ} (g : ℕ → S) (h : ∀ k < n, op (g k) (g 0) (g (k + 1))) : Power op (g 0) n (g n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨g n, ih fun k l => h k (l.trans n.lt_succ_self), h n n.lt_succ_self⟩
theorem of_idempotent (i : Idempotent op) : Partial.Radicable op := fun a n => ⟨a, by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨a, ih, i a⟩⟩
theorem not_square {a : S} (h : ∀ x, ¬ op x x a) : ¬ Partial.Radicable op := fun r => by
  obtain ⟨x, _, rfl, e⟩ := r a 1; exact h _ e
/-- Part of the real numbers, where a smaller share of a number of this part is there too. -/
theorem sum {P : ℝ → Prop} (s : ∀ a t, P a → 0 ≤ t → t ≤ 1 → P (t * a)) :
    Partial.Radicable (fun a b c => a.1 + b.1 = c.1 : {x // P x} → {x // P x} → {x // P x} → Prop) := fun a n => by
  have p : (0 : ℝ) < n + 1 := by positivity
  let g : ℕ → {x // P x} := fun k => if h : k ≤ n then ⟨(k + 1) / (n + 1) * a.1, s _ _ a.2 (by positivity) (by
    rw [div_le_one p]; exact_mod_cast Nat.succ_le_succ h)⟩ else a
  have e : g n = a := by simp only [g, dif_pos le_rfl]; exact Subtype.ext (by show (n + 1 : ℝ) / (n + 1) * a.1 = a.1; rw [div_self p.ne', one_mul])
  refine ⟨g 0, e ▸ path g fun k hk => ?_⟩
  simp only [g, dif_pos hk.le, dif_pos (Nat.zero_le n), dif_pos (Nat.succ_le_of_lt hk)]
  push_cast; ring
theorem nonzero {A : Type*} [Hypercomplex A] {i : A} (hi : i * i = -1) :
    Partial.Radicable (fun a b c => a.1 * b.1 = c.1 : {a : A // a ≠ 0} → {a : A // a ≠ 0} → {a : A // a ≠ 0} → Prop) := fun a n => by
  obtain ⟨u, z, hu, _, e⟩ := Hypercomplex.in_slice hi a.1
  have r := ComplexRoots.root_pow n.succ_ne_zero z
  have z0 : z ≠ 0 := fun q => a.2 (by rw [← e, q]; simp [Hypercomplex.slice])
  have w0 : z ^ (1 / (n.succ : ℕ) : ℂ) ≠ 0 := fun q => z0 (by rw [← r, q, zero_pow n.succ_ne_zero])
  generalize z ^ (1 / (n.succ : ℕ) : ℂ) = w at r w0
  let g : ℕ → {a : A // a ≠ 0} := fun k => ⟨Hypercomplex.slice u (w ^ (k + 1)), fun q => pow_ne_zero (k + 1) w0
    (Hypercomplex.slice_injective hu (q.trans (by simp [Hypercomplex.slice])))⟩
  have e : g n = a := Subtype.ext (by show Hypercomplex.slice u (w ^ (n + 1)) = a.1; rw [r, e])
  exact ⟨g 0, e ▸ path g fun k _ => by
    show Hypercomplex.slice u (w ^ (k + 1)) * Hypercomplex.slice u (w ^ (0 + 1)) = Hypercomplex.slice u (w ^ (k + 1 + 1))
    rw [← Hypercomplex.slice_mul hu]; congr 1; ring⟩
/-- `2ⁿ` is more than `n`, so 2 is not a root of a number by itself. -/
theorem not_root {a : S} (k : ∀ x, op x x a → ∃ n : ℕ, 2 ^ n = n) : ¬ Partial.Radicable op := not_square fun x o => by
  obtain ⟨n, e⟩ := k x o; exact (Nat.lt_two_pow_self (n := n)).ne' e
theorem not_tetration {S : Type*} [Ring S] [CharZero S] {pow : S → S → S → Prop} (p : Tetration.Powers pow) :
    ¬ Partial.Radicable (Tetration.Tetration pow) := not_square (a := 2) fun x h => by
  obtain ⟨n, rfl, t⟩ := h
  exact tower_self n (by exact_mod_cast ((p.towers n n 2).mp t).symm)
theorem speeds : Partial.Radicable Speeds.add := fun a n => by
  rcases eq_or_lt_of_le a.2.1 with h | h
  · refine ⟨a, ?_⟩
    have i : Speeds.add a a a := by rw [Speeds.add, ← h]; norm_num
    induction n with
    | zero => rfl
    | succ n ih => exact ⟨a, ih, i⟩
  rcases eq_or_lt_of_le a.2.2 with k | k
  · refine ⟨a, ?_⟩
    have i : Speeds.add a a a := by rw [Speeds.add, k]; norm_num
    induction n with
    | zero => rfl
    | succ n ih => exact ⟨a, ih, i⟩
  obtain ⟨w, p, e⟩ := speed_root ⟨h, k⟩ n
  have b (k : ℕ) := speed p k
  let g : ℕ → Speeds.I := fun k => ⟨_, (b k).1.le, (b k).2.le⟩
  have e : g n = a := Subtype.ext e
  refine ⟨g 0, e ▸ path g fun k _ => ⟨?_, speed_add p k⟩⟩
  have := b k; have := b 0
  show 1 + _ * _ ≠ 0
  nlinarith [mul_pos (by linarith [(b k).1] : 0 < 1 + (w ^ (k + 1) - 1) / (w ^ (k + 1) + 1)) (by linarith [(b 0).1] : 0 < 1 + (w ^ (0 + 1) - 1) / (w ^ (0 + 1) + 1)),
    mul_pos (by linarith [(b k).2] : 0 < 1 - (w ^ (k + 1) - 1) / (w ^ (k + 1) + 1)) (by linarith [(b 0).2] : 0 < 1 - (w ^ (0 + 1) - 1) / (w ^ (0 + 1) + 1))]
end Parts

end Odbas.Radicable
