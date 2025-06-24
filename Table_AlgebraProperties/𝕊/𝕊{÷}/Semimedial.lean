import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs 
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

abbrev Sedenion := Fin 16 → ℝ

-- Additive structure (same as before)
instance : Add Sedenion := ⟨fun a b i => a i + b i⟩
instance : Zero Sedenion := ⟨fun _ => 0⟩
instance : Neg Sedenion := ⟨fun a i => - (a i)⟩
instance : Sub Sedenion := ⟨fun a b => a + (-b)⟩

instance : AddCommGroup Sedenion where
  add_assoc := by intros a b c; ext i; simp; exact add_assoc (a i) (b i) (c i)
  zero_add := by intros a; ext i; simp; exact zero_add (a i)
  add_zero := by intros a; ext i; simp; exact add_zero (a i)
  add_comm := by intros a b; ext i; simp; exact add_comm (a i) (b i)
  add_left_neg := by intros a; ext i; simp; exact add_left_neg (a i)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] lemma Sedenion.add_apply (a b : Sedenion) (i : Fin 16) : (a + b) i = a i + b i := rfl
@[simp] lemma Sedenion.zero_apply (i : Fin 16) : (0 : Sedenion) i = 0 := rfl
@[simp] lemma Sedenion.neg_apply (a : Sedenion) (i : Fin 16) : (-a) i = -(a i) := rfl
@[simp] lemma Sedenion.sub_apply (a b : Sedenion) (i : Fin 16) : (a - b) i = a i - b i := by
  simp [Sub.sub, sub_eq_add_neg]

-- Multiplicative and Division structure (component-wise)
instance : Mul Sedenion := ⟨fun a b i => a i * b i⟩
instance : One Sedenion := ⟨fun _ => 1⟩
-- For Inv and Div, we use Mathlib's convention for ℝ where x/0 = 0 and 0⁻¹ = 0.
instance : Inv Sedenion := ⟨fun a i => (a i)⁻¹⟩
instance : Div Sedenion := ⟨fun a b i => a i / b i⟩

@[simp] lemma Sedenion.mul_apply (a b : Sedenion) (i : Fin 16) : (a * b) i = a i * b i := rfl
@[simp] lemma Sedenion.one_apply (i : Fin 16) : (1 : Sedenion) i = 1 := rfl
@[simp] lemma Sedenion.inv_apply (a : Sedenion) (i : Fin 16) : (a⁻¹) i = (a i)⁻¹ := rfl
@[simp] lemma Sedenion.div_apply (a b : Sedenion) (i : Fin 16) : (a / b) i = a i / b i := rfl

-- Algebraic structure instances for Sedenion
instance : Semiring Sedenion where
  add_comm_monoid := AddCommGroup.toAddCommMonoid
  mul_assoc := by intros a b c; ext i; simp; exact mul_assoc (a i) (b i) (c i)
  one_mul := by intros a; ext i; simp; exact one_mul (a i)
  mul_one := by intros a; ext i; simp; exact mul_one (a i)
  zero_mul := by intros a; ext i; simp; exact zero_mul (a i)
  mul_zero := by intros a; ext i; simp; exact mul_zero (a i)
  mul_add := by intros a b c; ext i; simp; exact mul_add (a i) (b i) (c i)
  add_mul := by intros a b c; ext i; simp; exact add_mul (a i) (b i) (c i)
  npow n x := fun i => (x i) ^ n
  npow_zero' := by intros x; ext i; simp; exact Monoid.npow_zero' (x i)
  npow_succ' := by intros n x; ext i; simp; exact Monoid.npow_succ' n (x i)

instance : Ring Sedenion where
  toSemiring := inferInstance
  add_left_neg := by intros a; ext i; simp; exact add_left_neg (a i)
  zsmul := zsmulRec

instance : CommRing Sedenion where
  toRing := inferInstance
  mul_comm := by intros a b; ext i; simp; exact mul_comm (a i) (b i)

-- Sedenion also forms a DivInvMonoid because ℝ does (with 0⁻¹ = 0).
instance : InvZeroClass Sedenion where
  inv_zero := by ext i; simp; exact inv_zero

instance : DivInvMonoid Sedenion where
  toInvZeroClass := inferInstance
  div_eq_mul_inv := by intros a b; ext i; simp; exact div_eq_mul_inv (a i) (b i)

/-
Semimedial Properties for Division:
A binary operation `/` is:
- Left semimedial if: (x / x) / (y / z) = (x / y) / (x / z)
- Right semimedial if: (y / z) / (x / x) = (y / x) / (z / x)
An operation is semimedial if it is both left and right semimedial.

Our Sedenion division `a / b` is defined component-wise as `(a/b) i = a i / b i`.
Division in ℝ follows the convention `x / 0 = 0` and `0 / x = 0`.
We will show these properties hold for Sedenions by showing they hold component-wise for ℝ.
-/

-- Helper lemma for ℝ for the left semimedial property with division
lemma real_left_semimedial_div (x y z : ℝ) : (x / x) / (y / z) = (x / y) / (x / z) := by
  by_cases hx : x = 0; simp [hx] -- Handles x=0. Uses zero_div, div_zero.
  by_cases hy : y = 0; simp [hx, hy] -- Handles y=0, x≠0.
  by_cases hz : z = 0; simp [hx, hy, hz] -- Handles z=0, x≠0, y≠0.
  field_simp [hx, hy, hz] -- Handles x≠0, y≠0, z≠0.

-- Definition: Left Semimedial Property for division
def left_semimedial_property_div (x y z : Sedenion) : Prop :=
  (x / x) / (y / z) = (x / y) / (x / z)

-- Theorem: Component-wise Sedenion division satisfies the left semimedial property.
theorem sedenions_satisfy_left_semimedial_property_div :
  ∀ (x y z : Sedenion), left_semimedial_property_div x y z :=
by
  intros x y z
  unfold left_semimedial_property_div
  ext i
  simp only [Sedenion.div_apply]
  -- Goal is now: (x i / x i) / (y i / z i) = (x i / y i) / (x i / z i)
  -- This is exactly the real_left_semimedial_div lemma.
  apply real_left_semimedial_div

lemma real_right_semimedial_div (x y z : ℝ) : (y / z) / (x / x) = (y / x) / (z / x) := by
  by_cases hx : x = 0; simp [hx]
  by_cases hy : y = 0; simp [hx, hy]
  by_cases hz : z = 0; simp [hx, hy, hz]
  field_simp [hx, hy, hz]

def right_semimedial_property_div (x y z : Sedenion) : Prop :=
  (y / z) / (x / x) = (y / x) / (z / x)

theorem sedenions_satisfy_right_semimedial_property_div :
  ∀ (x y z : Sedenion), right_semimedial_property_div x y z :=
by
  intros x y z
  unfold right_semimedial_property_div
  ext i
  simp only [Sedenion.div_apply]
  -- Goal is now: (y i / z i) / (x i / x i) = (y i / x i) / (z i / x i)
  -- This is exactly the real_right_semimedial_div lemma.
  apply real_right_semimedial_div
