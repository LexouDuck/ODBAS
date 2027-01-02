import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel
import Odbas.Hypercomplex
import Odbas.Octonions

/-! Artin's theorem, for the octonions: what two of them give by products is associative.

Everything that two octonions a and b give is a sum of 1, a, b and ab, with real factors. On these, what is missing
to be associative is (xy)z − x(yz). It changes its sign when two of the three are swapped, so that it is 0 as soon as
two are the same, and it only depends on the one with a, b and ab: this one is 0 too. -/

namespace Odbas.Hypercomplex
variable {A : Type*} [Hypercomplex A]

/-- What is missing to be associative. -/
def gap (x y z : A) : A := x * y * z - x * (y * z)
theorem gap_add₁ (x x' y z : A) : gap (x + x') y z = gap x y z + gap x' y z := by simp only [gap, add_mul]; abel
theorem gap_add₂ (x y y' z : A) : gap x (y + y') z = gap x y z + gap x y' z := by simp only [gap, mul_add, add_mul]; abel
theorem gap_add₃ (x y z z' : A) : gap x y (z + z') = gap x y z + gap x y z' := by simp only [gap, mul_add]; abel
theorem gap_smul₁ (r : ℝ) (x y z : A) : gap (r • x) y z = r • gap x y z := by simp only [gap, scale_left, smul_sub]
theorem gap_smul₂ (r : ℝ) (x y z : A) : gap x (r • y) z = r • gap x y z := by simp only [gap, scale_left, scale_right, smul_sub]
theorem gap_smul₃ (r : ℝ) (x y z : A) : gap x y (r • z) = r • gap x y z := by simp only [gap, scale_right, smul_sub]
theorem gap_one₁ (y z : A) : gap 1 y z = 0 := by simp [gap]
theorem gap_one₂ (x z : A) : gap x 1 z = 0 := by simp [gap]
theorem gap_one₃ (x y : A) : gap x y 1 = 0 := by simp [gap]

section
variable (left : ∀ a b : A, a * a * b = a * (a * b)) (right : ∀ a b : A, b * a * a = b * (a * a))
  (moufang : ∀ a b c : A, a * (b * (a * c)) = a * b * a * c)
include left right

theorem gap_left (a b : A) : gap a a b = 0 := by rw [gap, left, sub_self]
theorem gap_right (a b : A) : gap b a a = 0 := by rw [gap, right, sub_self]
theorem gap_swap₁ (x y z : A) : gap x y z = -gap y x z := by
  have := gap_left left right (x + y) z
  rw [gap_add₁, gap_add₂, gap_add₂, gap_left left right, gap_left left right, zero_add, add_zero] at this
  exact eq_neg_of_add_eq_zero_left this
theorem gap_swap₂ (x y z : A) : gap x y z = -gap x z y := by
  have := gap_right left right (y + z) x
  rw [gap_add₂, gap_add₃, gap_add₃, gap_right left right, gap_right left right, zero_add, add_zero] at this
  exact eq_neg_of_add_eq_zero_left this
theorem gap_middle (a b : A) : gap a b a = 0 := by rw [gap_swap₂ left right, gap_left left right, neg_zero]

include moufang in
theorem gap_product (a b : A) : gap a b (a * b) = 0 := by
  have h : gap a b (a * b) + gap (a * b) a b = 0 := by
    have m := moufang a b b
    simp only [gap]; rw [m]; abel
  have e : gap (a * b) a b = gap a b (a * b) := by
    rw [gap_swap₁ left right, gap_swap₂ left right a, neg_neg]
  rw [e] at h
  have h : (2 : ℝ) • gap a b (a * b) = 0 := by rw [two_smul]; exact h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

/-- All that a and b give. -/
def both (a b : A) : Submodule ℝ A := Submodule.span ℝ {1, a, b, a * b}
omit left right in
theorem mem₁ (a b : A) : 1 ∈ both a b := Submodule.subset_span (by simp)
omit left right in
theorem mem_a (a b : A) : a ∈ both a b := Submodule.subset_span (by simp)
omit left right in
theorem mem_b (a b : A) : b ∈ both a b := Submodule.subset_span (by simp)
omit left right in
theorem mem_ab (a b : A) : a * b ∈ both a b := Submodule.subset_span (by simp)
omit left right in
theorem mem_square {a b x : A} (h : x ∈ both a b) : x * x ∈ both a b := by
  have : x * x = trace x • x - normSq x • 1 := by
    have := mul_star x
    rw [star_eq, mul_sub, scale_right, mul_one] at this
    rw [← this]; abel
  rw [this]; exact sub_mem (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ (mem₁ a b))
omit left right in
/-- From the square of x + y. -/
theorem mem_swap {a b x y : A} (hx : x ∈ both a b) (hy : y ∈ both a b) (h : x * y ∈ both a b) : y * x ∈ both a b := by
  have e : y * x = (x + y) * (x + y) - x * x - y * y - x * y := by rw [add_mul, mul_add, mul_add]; abel
  rw [e]
  exact sub_mem (sub_mem (sub_mem (mem_square (add_mem hx hy)) (mem_square hx)) (mem_square hy)) h
theorem mem_mul {a b x y : A} (hx : x ∈ both a b) (hy : y ∈ both a b) : x * y ∈ both a b := by
  have a1 := mem₁ a b; have aa := mem_a a b; have ab := mem_b a b; have ac := mem_ab a b
  -- a (ab) = (aa) b, and (ab) b = a (bb)
  have i : a * (a * b) ∈ both a b := by
    rw [← left]
    have : a * a = trace a • a - normSq a • 1 := by
      have := mul_star a
      rw [star_eq, mul_sub, scale_right, mul_one] at this
      rw [← this]; abel
    rw [this, sub_mul, scale_left, scale_left, one_mul]
    exact sub_mem (Submodule.smul_mem _ _ ac) (Submodule.smul_mem _ _ ab)
  have j : a * b * b ∈ both a b := by
    rw [right]
    have : b * b = trace b • b - normSq b • 1 := by
      have := mul_star b
      rw [star_eq, mul_sub, scale_right, mul_one] at this
      rw [← this]; abel
    rw [this, mul_sub, scale_right, scale_right, mul_one]
    exact sub_mem (Submodule.smul_mem _ _ ac) (Submodule.smul_mem _ _ aa)
  have parts : ∀ x ∈ ({1, a, b, a * b} : Set A), ∀ y ∈ ({1, a, b, a * b} : Set A), x * y ∈ both a b := by
    rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;> first
      | (rw [one_mul]; assumption)
      | (rw [mul_one]; assumption)
      | assumption
      | exact mem_square (by assumption)
      | exact mem_swap (by assumption) (by assumption) (by assumption)
  refine Submodule.span_induction (p := fun x _ => x * y ∈ both a b) (fun x hx => ?_) (by rw [zero_mul]; exact zero_mem _)
    (fun x x' _ _ h h' => by rw [add_mul]; exact add_mem h h') (fun r x _ h => by rw [scale_left]; exact Submodule.smul_mem _ _ h) hx
  exact Submodule.span_induction (p := fun y _ => x * y ∈ both a b) (fun y hy => parts x hx y hy) (by rw [mul_zero]; exact zero_mem _)
    (fun y y' _ _ h h' => by rw [mul_add]; exact add_mem h h') (fun r y _ h => by rw [scale_right]; exact Submodule.smul_mem _ _ h) hy

include moufang in
theorem gap_both {a b x y z : A} (hx : x ∈ both a b) (hy : y ∈ both a b) (hz : z ∈ both a b) : gap x y z = 0 := by
  have g := gap_product left right moufang a b
  have l (x y) := gap_left left right x y
  have r (x y) := gap_right left right x y
  have m (x y) := gap_middle left right x y
  have s₁ (x y z) := gap_swap₁ left right x y z
  have s₂ (x y z) := gap_swap₂ left right x y z
  have parts : ∀ x ∈ ({1, a, b, a * b} : Set A), ∀ y ∈ ({1, a, b, a * b} : Set A), ∀ z ∈ ({1, a, b, a * b} : Set A), gap x y z = 0 := by
    have p1 : gap a (a * b) b = 0 := by rw [s₂, g, neg_zero]
    have p2 : gap b a (a * b) = 0 := by rw [s₁, g, neg_zero]
    have p3 : gap b (a * b) a = 0 := by rw [s₂, p2, neg_zero]
    have p4 : gap (a * b) a b = 0 := by rw [s₁, p1, neg_zero]
    have p5 : gap (a * b) b a = 0 := by rw [s₁, p3, neg_zero]
    rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) z (rfl | rfl | rfl | rfl) <;> first
      | exact gap_one₁ _ _
      | exact gap_one₂ _ _
      | exact gap_one₃ _ _
      | exact l _ _
      | exact r _ _
      | exact m _ _
      | assumption
  refine Submodule.span_induction (p := fun x _ => gap x y z = 0) (fun x hx => ?_) (by simp [gap])
    (fun x x' _ _ h h' => by rw [gap_add₁, h, h', add_zero]) (fun r x _ h => by rw [gap_smul₁, h, smul_zero]) hx
  refine Submodule.span_induction (p := fun y _ => gap x y z = 0) (fun y hy => ?_) (by simp [gap])
    (fun x x' _ _ h h' => by rw [gap_add₂, h, h', add_zero]) (fun r x _ h => by rw [gap_smul₂, h, smul_zero]) hy
  exact Submodule.span_induction (p := fun z _ => gap x y z = 0) (fun z hz => parts x hx y hy z hz) (by simp [gap])
    (fun x x' _ _ h h' => by rw [gap_add₃, h, h', add_zero]) (fun r x _ h => by rw [gap_smul₃, h, smul_zero]) hz

include moufang in
theorem artin : Binary.Diassociative ((· * ·) : A → A → A) := fun a b x y z hx hy hz => by
  have all : ∀ x, Binary.Generated ((· * ·) : A → A → A) a b x → x ∈ both a b := fun x h => by
    induction h with
    | left => exact mem_a a b
    | right => exact mem_b a b
    | both _ _ p q => exact mem_mul left right p q
  exact sub_eq_zero.mp (gap_both left right moufang (all x hx) (all y hy) (all z hz))

include moufang in
/-- On a part of them, too. -/
theorem artin_part {S : Type*} {op : S → S → S} (i : S → A) (inj : Function.Injective i) (same : ∀ a b, i (op a b) = i a * i b) :
    Binary.Diassociative op := fun a b x y z hx hy hz => by
  have all : ∀ x, Binary.Generated op a b x → Binary.Generated ((· * ·) : A → A → A) (i a) (i b) (i x) := fun x h => by
    induction h with
    | left => exact .left
    | right => exact .right
    | both _ _ p q => rw [same]; exact .both p q
  exact inj (by rw [same, same, same, same]; exact artin left right moufang _ _ _ _ _ (all x hx) (all y hy) (all z hz))
end

end Odbas.Hypercomplex
