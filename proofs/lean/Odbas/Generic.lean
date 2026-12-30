import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Abel
import Odbas.Binary
import Odbas.Pair

/-! Proofs that work for every commutative group, ring or field, for the files in `Proofs/` to
use: addition on ℚ, ℂ, 𝔽ₚ… has the same properties for the same reasons.

This needs Mathlib, so it is not part of `import Odbas`.

What fails is refuted by an element: `x ≠ 0`, or `x + x ≠ 0` when it takes more than that,
since `a + a = b + b` does hold in 𝔽₂. -/

namespace Odbas.Generic
open Binary Pair

/-- 2 commutes with every number, even when × is not commutative, nor associative. -/
theorem mul_not_centerless {R : Type*} [NonAssocRing R] [Nontrivial R] :
    ¬ Centerless ((· * ·) : R → R → R) :=
  not_centerless (e := 1) (z := 1 + 1) (fun a => ⟨mul_one a, one_mul a⟩)
    (fun a => by show (1 + 1) * a = a * (1 + 1); rw [add_mul, mul_add, one_mul, mul_one])
    (add_ne_left.mpr one_ne_zero)

section Add
variable {G : Type*} [AddCommGroup G]

theorem add_closed : Closed ((· + ·) : G → G → G) := fun _ _ => ⟨_, rfl⟩
theorem add_associative : Associative ((· + ·) : G → G → G) := add_assoc
theorem add_commutative : Commutative ((· + ·) : G → G → G) := add_comm
theorem add_unital : Unital ((· + ·) : G → G → G) :=
  ⟨0, fun a => ⟨add_zero a, zero_add a⟩, fun e h => (add_zero e).symm.trans (h 0).2⟩
theorem add_inversible : Inversible ((· + ·) : G → G → G) :=
  ⟨0, fun a => ⟨add_zero a, zero_add a⟩, fun a => ⟨-a, add_neg_cancel a, neg_add_cancel a⟩⟩
theorem add_left_cancellative : LeftCancellative ((· + ·) : G → G → G) :=
  fun _ _ _ => add_left_cancel
theorem add_wellDefined : WellDefined ((· + ·) : G → G → G) := by
  rintro a b c d rfl rfl; rfl

variable {x : G}
theorem add_not_idempotent (h : x ≠ 0) : ¬ Idempotent ((· + ·) : G → G → G) :=
  fun i => h (add_eq_left.mp (i x))
theorem add_not_unipotent (h : x + x ≠ 0) : ¬ Unipotent ((· + ·) : G → G → G) :=
  fun u => h ((u x 0).trans (add_zero 0))
theorem add_not_leftAbsorbant (h : x ≠ 0) : ¬ LeftAbsorbant ((· + ·) : G → G → G) :=
  fun ⟨_, z⟩ => h (add_eq_left.mp (z x))
theorem add_not_leftZeropotent (h : x ≠ 0) : ¬ LeftZeropotent ((· + ·) : G → G → G) :=
  fun z => h (add_eq_right.mp (z 0 x))
theorem add_not_leftUnar (h : x ≠ 0) : ¬ LeftUnar ((· + ·) : G → G → G) :=
  fun u => h (add_left_cancel (u 0 x 0))
theorem add_not_leftAutodistributive (h : x ≠ 0) :
    ¬ LeftAutodistributive ((· + ·) : G → G → G) :=
  fun d => h (by simpa using d x 0 0)
theorem add_power (x : G) (n : ℕ) : power ((· + ·) : G → G → G) x n = (n + 1) • x := by
  induction n with
  | zero => exact (one_nsmul x).symm
  | succ n ih => exact (congrArg (· + x) ih).trans (succ_nsmul x (n + 1)).symm
theorem add_not_periodic (h : ∀ n : ℕ, (n + 1) • x ≠ 0) :
    ¬ Periodic ((· + ·) : G → G → G) := fun ⟨e, he, p⟩ => by
  obtain ⟨n, hn⟩ := p x
  exact h n ((add_power x n).symm.trans (hn.trans ((zero_add e).symm.trans (he 0).1)))

end Add

section Sub
variable {G : Type*} [AddCommGroup G]

theorem sub_closed : Closed ((· - ·) : G → G → G) := fun _ _ => ⟨_, rfl⟩
theorem sub_wellDefined : WellDefined ((· - ·) : G → G → G) := by
  rintro a b c d rfl rfl; rfl
theorem sub_rightUnital : RightUnital ((· - ·) : G → G → G) :=
  ⟨0, sub_zero, fun e h => by simpa using h 0⟩
/-- 0 is neutral on the right only, and every element is its own inverse. -/
theorem sub_weaklyInversible : WeaklyInversible ((· - ·) : G → G → G) :=
  ⟨0, .inr sub_zero, fun a => ⟨a, sub_self a, sub_self a⟩⟩
theorem sub_leftDivisible : LeftDivisible ((· - ·) : G → G → G) :=
  fun a b => ⟨b + a, add_sub_cancel_right b a, fun _ h => eq_add_of_sub_eq h⟩
theorem sub_rightDivisible : RightDivisible ((· - ·) : G → G → G) :=
  fun a b => ⟨a - b, sub_sub_cancel a b, fun y (h : a - y = b) => by rw [← h, sub_sub_cancel]⟩
theorem sub_unipotent : Unipotent ((· - ·) : G → G → G) :=
  fun a b => (sub_self a).trans (sub_self b).symm
theorem sub_medial : Medial ((· - ·) : G → G → G) := fun a b c d => sub_sub_sub_comm a b c d
theorem sub_jordanIdentity : JordanIdentity ((· - ·) : G → G → G) := fun a b => by
  show a - b - (a - a) = a - (b - (a - a)); abel

variable {x : G}
theorem sub_not_leftUnital (h : x + x ≠ 0) : ¬ LeftUnital ((· - ·) : G → G → G) :=
  fun ⟨e, l, _⟩ => by
    have e0 : e = 0 := by simpa using l 0
    subst e0
    exact h (by simpa [neg_eq_iff_add_eq_zero] using l x)
theorem sub_not_associative (h : x + x ≠ 0) : ¬ Associative ((· - ·) : G → G → G) :=
  fun a => h (by simpa [neg_eq_iff_add_eq_zero] using a 0 0 x)
theorem sub_not_flexible (h : x + x ≠ 0) : ¬ Flexible ((· - ·) : G → G → G) :=
  fun f => h (by simpa using (f x 0).symm)
theorem sub_not_commutative (h : x + x ≠ 0) : ¬ Commutative ((· - ·) : G → G → G) :=
  fun c => h (by simpa [neg_eq_iff_add_eq_zero] using c 0 x)
theorem sub_not_leftAlternative (h : x + x ≠ 0) : ¬ LeftAlternative ((· - ·) : G → G → G) :=
  fun a => h (by simpa [neg_eq_iff_add_eq_zero] using a 0 x)
theorem sub_not_rightAlternative (h : x + x ≠ 0) : ¬ RightAlternative ((· - ·) : G → G → G) :=
  fun a => h (by simpa using a (-x) 0)
theorem sub_not_idempotent (h : x ≠ 0) : ¬ Idempotent ((· - ·) : G → G → G) :=
  fun i => h ((i x).symm.trans (sub_self x))
theorem sub_not_leftAbsorbant (h : x ≠ 0) : ¬ LeftAbsorbant ((· - ·) : G → G → G) :=
  fun ⟨_, z⟩ => h (sub_eq_self.mp (z x))
theorem sub_not_rightAbsorbant (h : x ≠ 0) : ¬ RightAbsorbant ((· - ·) : G → G → G) :=
  fun ⟨_, z⟩ => h (sub_left_injective ((z x).trans (z 0).symm))
theorem sub_not_leftZeropotent (h : x ≠ 0) : ¬ LeftZeropotent ((· - ·) : G → G → G) :=
  fun z => h (by simpa using z 0 x)
theorem sub_not_rightZeropotent (h : x ≠ 0) : ¬ RightZeropotent ((· - ·) : G → G → G) :=
  fun z => h (by simpa using z 0 x)
theorem sub_not_leftUnar (h : x ≠ 0) : ¬ LeftUnar ((· - ·) : G → G → G) :=
  fun u => h (sub_right_injective (u 0 x 0))
theorem sub_not_rightUnar (h : x ≠ 0) : ¬ RightUnar ((· - ·) : G → G → G) :=
  fun u => h (sub_left_injective (u 0 x 0))
theorem sub_not_leftAutodistributive (h : x ≠ 0) :
    ¬ LeftAutodistributive ((· - ·) : G → G → G) :=
  fun d => h (by simpa using d x 0 0)
theorem sub_not_rightAutodistributive (h : x ≠ 0) :
    ¬ RightAutodistributive ((· - ·) : G → G → G) :=
  fun d => h (by simpa using (d x 0 0).symm)
theorem sub_uniquelyRegular : UniquelyRegular ((· - ·) : G → G → G) := fun a =>
  ⟨-a, ⟨by simp, by simp⟩, fun y ⟨h, _⟩ => by simpa [sub_right_comm] using congrArg (- ·) h⟩
theorem sub_not_powerAssociative (h : x + x ≠ 0) : ¬ PowerAssociative ((· - ·) : G → G → G) :=
  fun p => h (by have : x - (x - x) = x - x - x := p x 0 1; simpa [eq_neg_iff_add_eq_zero] using this)
theorem sub_not_moufang (h : x + x ≠ 0) : ¬ Moufang ((· - ·) : G → G → G) :=
  fun p => h (by simpa using p x 0 0)
theorem add_sub_not_modular (h : x + x ≠ 0) : ¬ Pair.Modular ((· + ·) : G → G → G) (· - ·) :=
  fun p => h (by simpa [eq_neg_iff_add_eq_zero] using p 0 0 x)
theorem add_sub_not_noZeroDivisors (h : x ≠ 0) :
    ¬ Pair.NoZeroDivisors ((· + ·) : G → G → G) (· - ·) := fun ⟨z, n, d⟩ => by
  obtain rfl : z = 0 := (zero_add z).symm.trans (n 0).1
  exact (d x x (sub_self x)).elim h h
theorem add_sub_not_leftDistributive (h : x ≠ 0) :
    ¬ Pair.LeftDistributive ((· + ·) : G → G → G) (· - ·) :=
  fun d => h (by simpa using d x 0 0)
theorem add_sub_not_rightDistributive (h : x ≠ 0) :
    ¬ Pair.RightDistributive ((· + ·) : G → G → G) (· - ·) :=
  fun d => h (by simpa using d x 0 0)

end Sub

/-! Multiplication and division in a commutative group are the same, written otherwise: they are +
and − on `Additive G`, so these lemmas are used with `(G := Additive ℚˣ)`. -/

section Mul
-- not all of these need an associative multiplication, so that they also work for 𝕆 and 𝕊
variable {R : Type*} [NonAssocRing R]

theorem mul_closed : Closed ((· * ·) : R → R → R) := fun _ _ => ⟨_, rfl⟩
theorem mul_wellDefined : WellDefined ((· * ·) : R → R → R) := by
  rintro a b c d rfl rfl; rfl
theorem mul_associative {R : Type*} [Ring R] : Associative ((· * ·) : R → R → R) := mul_assoc
theorem mul_unital : Unital ((· * ·) : R → R → R) :=
  ⟨1, fun a => ⟨mul_one a, one_mul a⟩, fun e h => (mul_one e).symm.trans (h 1).2⟩
theorem mul_absorbant : Absorbant ((· * ·) : R → R → R) :=
  ⟨0, fun a => ⟨mul_zero a, zero_mul a⟩⟩

theorem mul_not_leftInversible [Nontrivial R] : ¬ LeftInversible ((· * ·) : R → R → R) :=
  fun ⟨e, n, i⟩ => by
    obtain ⟨b, hb⟩ := i 0
    have e0 : 0 = e := (mul_zero b).symm.trans hb
    subst e0
    exact zero_ne_one ((zero_mul 1).symm.trans (n 1).2)
theorem mul_not_rightInversible [Nontrivial R] : ¬ RightInversible ((· * ·) : R → R → R) :=
  fun ⟨e, n, i⟩ => by
    obtain ⟨b, hb⟩ := i 0
    have e0 : 0 = e := (zero_mul b).symm.trans hb
    subst e0
    exact zero_ne_one ((zero_mul 1).symm.trans (n 1).2)
theorem mul_not_leftCancellative [Nontrivial R] :
    ¬ LeftCancellative ((· * ·) : R → R → R) :=
  fun c => zero_ne_one (c 0 0 1 (by simp))
theorem mul_not_rightCancellative [Nontrivial R] :
    ¬ RightCancellative ((· * ·) : R → R → R) :=
  fun c => zero_ne_one (c 0 0 1 (by simp))
theorem mul_not_unipotent [Nontrivial R] : ¬ Unipotent ((· * ·) : R → R → R) :=
  fun u => zero_ne_one (α := R) (by simpa using u 0 1)
theorem mul_not_leftZeropotent [Nontrivial R] : ¬ LeftZeropotent ((· * ·) : R → R → R) :=
  fun z => zero_ne_one (α := R) (by simpa using z 1 0)
theorem mul_not_rightZeropotent [Nontrivial R] : ¬ RightZeropotent ((· * ·) : R → R → R) :=
  fun z => zero_ne_one (α := R) (by simpa using z 1 0)
theorem mul_not_leftUnar [Nontrivial R] : ¬ LeftUnar ((· * ·) : R → R → R) :=
  fun u => zero_ne_one (α := R) (by simpa using u 1 0 1)
theorem mul_not_rightUnar [Nontrivial R] : ¬ RightUnar ((· * ·) : R → R → R) :=
  fun u => zero_ne_one (α := R) (by simpa using u 1 0 1)
theorem mul_not_periodic [Nontrivial R] : ¬ Periodic ((· * ·) : R → R → R) := fun ⟨e, h, p⟩ => by
  obtain ⟨n, hn⟩ := p 0
  have z : power ((· * ·) : R → R → R) 0 n = 0 := by
    induction n with
    | zero => rfl
    | succ => exact mul_zero _
  exact zero_ne_one ((zero_mul 1).symm.trans ((z.symm.trans hn) ▸ (h 1).2))
theorem mul_not_idempotent {x : R} (h : x * x ≠ x) : ¬ Idempotent ((· * ·) : R → R → R) :=
  fun i => h (i x)
theorem mul_not_leftAutodistributive {x : R} (h : x * x ≠ x) :
    ¬ LeftAutodistributive ((· * ·) : R → R → R) :=
  fun d => h (by simpa using (d x 1 1).symm)
theorem mul_not_rightAutodistributive {x : R} (h : x * x ≠ x) :
    ¬ RightAutodistributive ((· * ·) : R → R → R) :=
  fun d => h (by simpa using (d x 1 1).symm)

theorem distributive_left : LeftDistributive ((· + ·) : R → R → R) (· * ·) := mul_add
theorem distributive_right : RightDistributive ((· + ·) : R → R → R) (· * ·) :=
  fun a b c => add_mul b c a
theorem annihilating : Annihilating ((· + ·) : R → R → R) (· * ·) :=
  ⟨0, fun a => ⟨⟨zero_add a, add_zero a⟩, zero_mul a, mul_zero a⟩⟩
theorem sub_anticommutative {G : Type*} [AddCommGroup G] :
    Pair.Anticommutative ((· + ·) : G → G → G) (· - ·) :=
  ⟨0, fun a => ⟨add_zero a, zero_add a⟩, fun a b => by show a - b + (b - a) = 0; abel⟩
theorem nonTrivial [Nontrivial R] : NonTrivial ((· + ·) : R → R → R) (· * ·) :=
  ⟨0, 1, fun a => ⟨add_zero a, zero_add a⟩, fun a => ⟨mul_one a, one_mul a⟩, one_ne_zero⟩
theorem noZeroDivisors [_root_.NoZeroDivisors R] :
    Pair.NoZeroDivisors ((· + ·) : R → R → R) (· * ·) :=
  ⟨0, fun a => ⟨add_zero a, zero_add a⟩, fun _ _ => mul_eq_zero.mp⟩
theorem not_absorptive [Nontrivial R] : ¬ Absorptive ((· + ·) : R → R → R) (· * ·) :=
  fun h => one_ne_zero (α := R) (by simpa using (h 1 1).1)
theorem mul_not_modular {x : R} (h : x * x ≠ x) : ¬ Pair.Modular ((· + ·) : R → R → R) (· * ·) :=
  fun m => h (by simpa using m x 0 1)
theorem not_anticommutative (h : (1 : R) + 1 ≠ 0) :
    ¬ Pair.Anticommutative ((· + ·) : R → R → R) (· * ·) := fun ⟨z, hz, ha⟩ => by
  have z0 : z = 0 := (zero_add z).symm.trans (hz 0).1
  exact h (by simpa [z0] using ha 1 1)
theorem not_complemented (h : (1 : R) + 1 ≠ 0) :
    ¬ Complemented ((· + ·) : R → R → R) (· * ·) := fun ⟨z, e, hz, he, hc⟩ => by
  have z0 : z = 0 := (zero_add z).symm.trans (hz 0).1
  have e1 : e = 1 := (one_mul e).symm.trans (he 1).1
  -- nothing goes with a = 1 + 1: b would be −1, and a × b = −(1 + 1)
  obtain ⟨b, h1, h2⟩ := hc (1 + 1)
  have hb : b = -1 := by
    have : b = 1 - (1 + 1) := eq_sub_of_add_eq' (h1.trans e1)
    simpa using this
  exact h (neg_eq_zero.mp (by simpa [hb, z0] using h2))
theorem not_noZeroDivisors {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) (h : x * y = 0) :
    ¬ Pair.NoZeroDivisors ((· + ·) : R → R → R) (· * ·) := fun ⟨z, hz, hd⟩ => by
  have z0 : z = 0 := (zero_add z).symm.trans (hz 0).1
  subst z0
  exact (hd x y h).elim hx hy
theorem not_nonZeroInversible {R : Type*} [Ring R] {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) (h : x * y = 0) :
    ¬ NonZeroInversible ((· + ·) : R → R → R) (· * ·) := fun ⟨z, e, _, hz, he, hi⟩ => by
  have z0 : z = 0 := (add_zero z).symm.trans (hz 0).1
  have e1 : e = 1 := (mul_one e).symm.trans (he 1).1
  subst z0 e1
  obtain ⟨b, _, hb⟩ := hi x hx
  replace hb : b * x = 1 := hb
  exact hy (by rw [← one_mul y, ← hb, mul_assoc, h, mul_zero])

end Mul

theorem mul_commutative {R : Type*} [CommRing R] : Commutative ((· * ·) : R → R → R) := mul_comm

theorem mul_uniquelyRegular {K : Type*} [DivisionRing K] :
    UniquelyRegular ((· * ·) : K → K → K) := fun a => by
  rcases eq_or_ne a 0 with rfl | h
  · exact ⟨0, ⟨by simp, by simp⟩, fun y ⟨_, g⟩ => by simpa using g.symm⟩
  · refine ⟨a⁻¹, ⟨by simp [h], by simp [h]⟩, fun y ⟨g, _⟩ => ?_⟩
    exact eq_inv_of_mul_eq_one_right (mul_right_cancel₀ h (g.trans (one_mul a).symm))

theorem nonZeroInversible {K : Type*} [DivisionRing K] :
    NonZeroInversible ((· + ·) : K → K → K) (· * ·) :=
  ⟨0, 1, zero_ne_one, fun a => ⟨zero_add a, add_zero a⟩, fun a => ⟨one_mul a, mul_one a⟩,
    fun a h => ⟨a⁻¹, mul_inv_cancel₀ h, inv_mul_cancel₀ h⟩⟩

end Odbas.Generic
