import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Defs 


abbrev Sedenion := Fin 16 → ℝ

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

@[simp] lemma Sedenion.sub_apply (a b : Sedenion) (i : Fin 16) : (a - b) i = a i - b i := by
  simp [Sub.sub, Add.add, Neg.neg, sub_eq_add_neg]

/-
Anti-Commutative Property for Subtraction:
a - b = -(b - a) for all a, b ∈ 𝕊?
-/
def subtraction_is_anti_commutative_prop (a b : Sedenion) : Prop :=
  a - b = -(b - a)

-- Theorem: Subtraction IS anti-commutative for all Sedenions.
theorem subtraction_is_anti_commutative_for_sedenions :
  ∀ (a b : Sedenion), subtraction_is_anti_commutative_prop a b :=
by
  intros a b -- For any Sedenions a, b
  unfold subtraction_is_anti_commutative_prop
  -- The goal is to prove a - b = -(b - a)
  -- This is a standard lemma in additive groups.
  -- -(b - a) = -(b + (-a)) = -b + (-(-a)) = -b + a = a + (-b) = a - b.
  exact neg_sub b a -- `neg_sub y x` proves `-(y - x) = x - y`. Here x=a, y=b.
                    -- So `neg_sub b a` proves `-(b - a) = a - b`.
                    -- The goal is `a - b = -(b - a)`, so we need `(neg_sub b a).symm` or similar.


  -- #check neg_sub -- neg_sub {G : Type u_1} [_inst_1 : AddGroup G] (x y : G) : -(x - y) = y - x
  -- So we want to prove `a - b = RHS`. Let `x=b`, `y=a` in `neg_sub`.
  -- `neg_sub b a` gives `-(b - a) = a - b`.
  -- Our goal is `a - b = -(b - a)`.
  -- So we can rewrite the RHS using `neg_sub b a`.
  rw [neg_sub b a]
  -- Goal becomes `a - b = a - b`, which is true by reflexivity.
  rfl


theorem subtraction_is_anti_commutative_for_sedenions_expanded :
  ∀ (a b : Sedenion), subtraction_is_anti_commutative_prop a b :=
by
  intros a b
  unfold subtraction_is_anti_commutative_prop
  -- LHS: a - b = a + (-b)
  -- RHS: -(b - a) = -(b + (-a))
  -- We want to show: a + (-b) = -(b + (-a))
  ext i -- Prove component-wise, though not strictly necessary if using AddGroup lemmas
  simp [Sedenion.sub_apply, Sedenion.neg_apply, Sedenion.add_apply, sub_eq_add_neg]
