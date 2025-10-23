import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs 
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Tactic.Abel

abbrev Sedenion := Fin 16 → ℝ

def constSedenion (r : ℝ) : Sedenion := fun _ => r

@[simp] lemma constSedenion_apply (r : ℝ) (i : Fin 16) : (constSedenion r) i = r := rfl

-- Additive structure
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
instance : Inv Sedenion := ⟨fun a i => (a i)⁻¹⟩
instance : Div Sedenion := ⟨fun a b i => a i / b i⟩

@[simp] lemma Sedenion.mul_apply (a b : Sedenion) (i : Fin 16) : (a * b) i = a i * b i := rfl
@[simp] lemma Sedenion.one_apply (i : Fin 16) : (1 : Sedenion) i = 1 := rfl
@[simp] lemma Sedenion.inv_apply (a : Sedenion) (i : Fin 16) : (a⁻¹) i = (a i)⁻¹ := rfl
@[simp] lemma Sedenion.div_apply (a b : Sedenion) (i : Fin 16) : (a / b) i = a i / b i := rfl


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

instance : InvZeroClass Sedenion where
  inv_zero := by ext i; simp; exact inv_zero

instance : DivInvMonoid Sedenion where
  toInvZeroClass := inferInstance
  div_eq_mul_inv := by intros a b; ext i; simp; exact div_eq_mul_inv (a i) (b i)

/-
Associative Property (for Division):
A binary operation `/` is associative if `(x / y) / z = x / (y / z)` for all `x, y, z`.

This property generally does NOT hold for division in ℝ (with x/0=0 convention).
For example, in `ℝ`, `(8/4)/2 = 1` but `8/(4/2) = 4`.
Thus, the property will not hold universally for Sedenions.
-/

def associative_property_div (x y z : Sedenion) : Prop :=
  (x / y) / z = x / (y / z)


theorem sedenions_are_not_associative_div :
  ¬ (∀ (x y z : Sedenion), associative_property_div x y z) :=
by
  intro h_all -- Assume for contradiction: ∀ x y z, (x/y)/z = x/(y/z)
  
  -- Define counterexample Sedenions.
  let x_ce : Sedenion := constSedenion 8.0
  let y_ce : Sedenion := constSedenion 4.0
  let z_ce : Sedenion := constSedenion 2.0
  
  -- The property h_all must hold for our counterexamples
  have h_prop_holds_for_ce : associative_property_div x_ce y_ce z_ce := h_all x_ce y_ce z_ce
  unfold associative_property_div at h_prop_holds_for_ce
  -- h_prop_holds_for_ce is now: (x_ce / y_ce) / z_ce = x_ce / (y_ce / z_ce)
  
  -- To show this leads to a contradiction, we check component-wise equality.
  let i₀ : Fin 16 := 0 -- Pick an arbitrary component
  have h_comp_eq : ((x_ce / y_ce) / z_ce) i₀ = (x_ce / (y_ce / z_ce)) i₀ :=
    congr_fun h_prop_holds_for_ce i₀
  
  -- Simplify using component-wise definitions
  simp only [Sedenion.div_apply, constSedenion_apply] at h_comp_eq
  -- h_comp_eq is now: ((8.0 / 4.0) / 2.0) = (8.0 / (4.0 / 2.0))
  
  -- This simplifies to 1.0 = 4.0 for real numbers, which is false.
  norm_num at h_comp_eq -- norm_num will simplify both sides and show the contradiction.

/-
Commentary:
The "associative property" for division, defined as `(x / y) / z = x / (y / z)` for all
Sedenions `x, y, z`, does not hold universally.
- This is because the identity fails for real number division.
  For example, if `xᵢ = 8, yᵢ = 4, zᵢ = 2`:
  LHS: `((xᵢ / yᵢ) / zᵢ) = (8 / 4) / 2 = 2 / 2 = 1`.
  RHS: `(xᵢ / (yᵢ / zᵢ)) = 8 / (4 / 2) = 8 / 2 = 4`.
  Since `1 ≠ 4`, real number division is not associative.

The proof formalizes this by choosing `x_ce = constSedenion 8.0`, `y_ce = constSedenion 4.0`,
and `z_ce = constSedenion 2.0`.
If Sedenion division were associative, then `(x_ce / y_ce) / z_ce = x_ce / (y_ce / z_ce)` would hold.
Component-wise, this leads to `((8.0 / 4.0) / 2.0) = (8.0 / (4.0 / 2.0))`, which simplifies
to `1.0 = 4.0`. This is a contradiction.
Therefore, Sedenion division (as defined component-wise) is not associative.

Note on edge cases with division by zero (where `r/0 = 0`):
- If `y=0, z≠0`: `(x/0)/z = 0/z = 0`. `x/(0/z) = x/0 = 0`. So `0=0` (holds).
- If `y≠0, z=0`: `(x/y)/0 = 0`. `x/(y/0) = x/0 = 0`. So `0=0` (holds).
- If `y=0, z=0`: `(x/0)/0 = 0/0 = 0`. `x/(0/0) = x/0 = 0`. So `0=0` (holds).
The counterexample requires `y` and `z` (and `y/z`) to be non-zero to exhibit non-associativity in the standard sense. The `8,4,2` example fulfills this.
-/
