import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Tactic.Abel

abbrev Sedenion := Fin 16 → ℝ

-- Helper to define a Sedenion with all components equal to a given real number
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

-- Definition of iterated division (left-associative "power" under division)
-- `pow_div x k` represents the (k+1)-th term in the sequence x, x/x, (x/x)/x, ...
def pow_div (x : Sedenion) : ℕ → Sedenion
  | 0     => x
  | k + 1 => (pow_div x k) / x

@[simp] lemma pow_div_zero (x : Sedenion) : pow_div x 0 = x := rfl
@[simp] lemma pow_div_succ (x : Sedenion) (k : ℕ) : pow_div x (k+1) = (pow_div x k) / x := rfl

-- Property for a single Sedenion x to be "unipotent under division"
-- (i.e., some iterated division results in the Sedenion 1)
def is_unipotent_under_div (x : Sedenion) : Prop :=
  ∃ (k : ℕ), pow_div x k = (1 : Sedenion)

-- Theorem: Not all Sedenions are unipotent under division.
theorem sedenions_are_not_universally_unipotent_div :
  ¬ (∀ (x : Sedenion), is_unipotent_under_div x) :=
by
  -- We want to prove ∃ x, ¬(is_unipotent_under_div x)
  -- which is ∃ x, ∀ k, pow_div x k ≠ 1
  rw [Not, Classical.not_forall_not] -- Changes goal to ∃ x, ¬is_unipotent_under_div x
  
  -- Let x_ce be the zero Sedenion.
  let x_ce : Sedenion := 0
  use x_ce -- Provide x_ce as the witness for the existential quantifier.
  
  -- Now we need to prove ¬(is_unipotent_under_div x_ce),
  -- which is ¬(∃ k, pow_div x_ce k = 1),
  -- which is ∀ k, pow_div x_ce k ≠ 1.
  intro h_exists_k_makes_it_one -- Assume for contradiction: ∃ k, pow_div x_ce k = 1
  obtain ⟨k_val, hk_eq_one⟩ := h_exists_k_makes_it_one
  
  -- First, prove by induction that `pow_div 0 k = 0` for all `k`.
  have h_pow_div_zero_is_zero : ∀ (j : ℕ), pow_div (0 : Sedenion) j = (0 : Sedenion) := by
    intro j
    induction j with
    | zero =>
      simp [pow_div_zero] -- pow_div 0 0 = 0
    | succ m ih =>
      simp only [pow_div_succ, ih] -- (pow_div 0 m) / 0 = 0 / 0
      ext i
      simp only [Sedenion.div_apply, Sedenion.zero_apply] -- (0 : ℝ) / (0 : ℝ)
      rw [div_zero] -- 0 / 0 = 0 in ℝ
      -- Goal becomes (0 : Sedenion).zero_apply i = 0, which is true by def.

  -- Apply this general result to our specific k_val
  have h_pow_div_kval_is_zero : pow_div (0 : Sedenion) k_val = (0 : Sedenion) :=
    h_pow_div_zero_is_zero k_val
  
  -- From hk_eq_one, we have `pow_div 0 k_val = 1`.
  -- So, `0 = 1` (Sedenion equality).
  rw [h_pow_div_kval_is_zero] at hk_eq_one -- Now hk_eq_one is: (0 : Sedenion) = (1 : Sedenion)
  
  -- This means `(0 : Sedenion) i = (1 : Sedenion) i` for any `i`.
  -- So, `0.0 = 1.0`, which is false.
  let i₀ : Fin 16 := 0
  have h_comp_eq := congr_fun hk_eq_one i₀
  simp only [Sedenion.zero_apply, Sedenion.one_apply] at h_comp_eq -- 0.0 = 1.0
  norm_num at h_comp_eq -- This proves the contradiction (0 = 1 is false).

/-
Commentary:
- If `x = (1 : Sedenion)`, then `pow_div x 0 = x = 1`. So `(1 : Sedenion)` is unipotent (with `k=0`).
- If `x` is a Sedenion where all components `xᵢ` are non-zero, then `(pow_div x 1)ᵢ = xᵢ / xᵢ = 1`.
  So `pow_div x 1 = (1 : Sedenion)`. Such Sedenions are unipotent (with `k=1`).
- However, if `x` is the zero Sedenion (`0`), then:
  `(pow_div 0 0) = 0`
  `(pow_div 0 1) = 0 / 0`. Component-wise, this is `0ℝ / 0ℝ = 0ℝ`. So `pow_div 0 1 = 0`.
  By induction, `pow_div 0 k = 0` for all `k ∈ ℕ`.
  Since `(0 : Sedenion) ≠ (1 : Sedenion)`, the zero Sedenion is not unipotent under this definition.
- More generally, if any component `xᵢ` of a Sedenion `x` is `0`, then `(pow_div x k)ᵢ` will always be `0`.
  Thus, `pow_div x k` can never equal `(1 : Sedenion)` (which has all components `1`) if `x` has any zero component.

The proof formalizes this by choosing `x_ce = (0 : Sedenion)`.
It first shows by induction that `pow_div 0 k = 0` for all `k`.
Then, it assumes for contradiction that `is_unipotent_under_div 0` is true, meaning
`∃ k_val` such that `pow_div 0 k_val = 1`.
This implies `0 = 1` (Sedenion equality).
Component-wise, this means `0.0 = 1.0`, which `norm_num` shows is false, leading to a contradiction.
Thus, the zero Sedenion is not unipotent, and the universal property
"all Sedenions are unipotent under division" is false.
-/
