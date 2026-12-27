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

instance : Mul Sedenion := ⟨fun a b i => a i * b i⟩
instance : One Sedenion := ⟨fun _ => 1⟩
instance : Inv Sedenion := ⟨fun a i => (a i)⁻¹⟩
instance : Div Sedenion := ⟨fun a b i => a i / b i⟩

@[simp] lemma Sedenion.mul_apply (a b : Sedenion) (i : Fin 16) : (a * b) i = a i * b i := rfl
@[simp] lemma Sedenion.one_apply (i : Fin 16) : (1 : Sedenion) i = 1 := rfl
@[simp] lemma Sedenion.inv_apply (a : Sedenion) (i : Fin 16) : (a⁻¹) i = (a i)⁻¹ := rfl
@[simp] lemma Sedenion.div_apply (a b : Sedenion) (i : Fin 16) : (a / b) i = a i / b i := rfl

-- Algebraic structure instances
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

-- Property for a single Sedenion x to be "nilpotent under division"
def is_nilpotent_under_div (x : Sedenion) : Prop :=
  ∃ (k : ℕ), pow_div x k = (0 : Sedenion)

-- Theorem: Not all Sedenions are nilpotent under division.
theorem sedenions_are_not_universally_nilpotent_div :
  ¬ (∀ (x : Sedenion), is_nilpotent_under_div x) :=
by
  -- We want to prove ∃ x, ¬(is_nilpotent_under_div x)
  -- which is ∃ x, ∀ k, pow_div x k ≠ 0
  rw [Not, Classical.not_forall_not] -- Changes goal to ∃ x, ¬is_nilpotent_under_div x
  
  -- Let x_ce be the Sedenion where all components are 1.0
  let x_ce : Sedenion := constSedenion 1.0
  use x_ce -- Provide x_ce as the witness for the existential quantifier.
  
  -- Now we need to prove ¬(is_nilpotent_under_div x_ce),
  -- which is ¬(∃ k, pow_div x_ce k = 0),
  -- which is ∀ k, pow_div x_ce k ≠ 0.
  intro h_exists_k_makes_it_zero -- Assume for contradiction: ∃ k, pow_div x_ce k = 0
  obtain ⟨k, hk_eq_zero⟩ := h_exists_k_makes_it_zero
  
  -- Prove by induction that (pow_div x_ce k) i = 1.0 for all k and i.
  -- Or more simply, pow_div x_ce k = constSedenion 1.0 for all k.
  have h_pow_div_is_one : ∀ (j : ℕ), pow_div x_ce j = constSedenion 1.0 := by
    intro j
    induction j with
    | zero =>
      simp [pow_div_zero, constSedenion] -- pow_div x_ce 0 = x_ce = constSedenion 1.0
    | succ m ih =>
      simp [pow_div_succ, ih] -- (pow_div x_ce m) / x_ce = (constSedenion 1.0) / (constSedenion 1.0)
      ext i
      simp only [Sedenion.div_apply, constSedenion_apply] -- (1.0 / 1.0)
      norm_num -- simplifies to 1.0
      -- Goal becomes constSedenion_apply 1.0 i = 1.0 which is true by def.

  have h_pow_div_k_is_one : pow_div x_ce k = constSedenion 1.0 := h_pow_div_is_one k
  
  -- From hk_eq_zero, we have pow_div x_ce k = 0.
  -- So, constSedenion 1.0 = 0 (the zero Sedenion).
  rw [h_pow_div_k_is_one] at hk_eq_zero -- Now hk_eq_zero is: constSedenion 1.0 = 0
  
  -- This means (constSedenion 1.0) i = (0 : Sedenion) i for any i.
  -- So, 1.0 = 0.0, which is false.
  let i₀ : Fin 16 := 0
  have h_comp_eq := congr_fun hk_eq_zero i₀
  simp only [constSedenion_apply, Sedenion.zero_apply] at h_comp_eq -- 1.0 = 0.0
  norm_num at h_comp_eq -- This proves the contradiction.

/-
`pow_div x k` where `k=0` corresponds to `x` (1st term), `k=1` to `x/x` (2nd term), etc.
So `x` is nilpotent if `∃ k ∈ ℕ` such that `pow_div x k = 0`.

This property does not hold universally for all Sedenions.
- If `x` is the zero Sedenion, then `pow_div x 0 = x = 0`. So the zero Sedenion is nilpotent (with `k=0`).
- If `x` is a Sedenion that has any non-zero component `xᵢ`:
  - `(pow_div x 0)ᵢ = xᵢ`
  - `(pow_div x 1)ᵢ = xᵢ / xᵢ = 1` (if `xᵢ ≠ 0`)
  - `(pow_div x 2)ᵢ = (xᵢ / xᵢ) / xᵢ = 1 / xᵢ` (if `xᵢ ≠ 0`)
  - `(pow_div x k)ᵢ = 1 / xᵢ^(k-1)` for `k ≥ 1` (if `xᵢ ≠ 0`).
  This sequence `xᵢ, 1, 1/xᵢ, 1/xᵢ², ...` for a non-zero `xᵢ` can never become `0`.
  Therefore, if `x` is not the zero Sedenion, `pow_div x k` can never be the zero Sedenion.
/-
