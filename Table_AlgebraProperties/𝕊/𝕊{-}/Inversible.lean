import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Defs


abbrev Sedenion := Fin 16 → ℝ

instance : Add Sedenion := ⟨fun a b i => a i + b i⟩
instance : Zero Sedenion := ⟨fun _ => 0⟩
instance : Neg Sedenion := ⟨fun a i => - (a i)⟩
instance : Sub Sedenion := ⟨fun a b => a + (-b)⟩ -- a - b = a + (-b)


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
  simp [Sub.sub, Add.add, Neg.neg, sub_eq_add_neg] -- sub_eq_add_neg comes from AddGroup

def Sedenion.fromReal (r : ℝ) : Sedenion := fun _ => r
def s_one : Sedenion := Sedenion.fromReal 1

/-
Invertible Property for Subtraction:
For an operation `op` and an identity `e`, `a` is invertible if there's `a_inv`
such that `a op a_inv = e` and `a_inv op a = e`.

For subtraction, the right identity is `0`. We'll use `0` as our target `e`.
So, for `a`, we seek `b` such that:
1. a - b = 0
2. b - a = 0
-/

-- Definition: `b` is a "subtractive inverse" of `a` if subtracting them in either order yields 0.
def is_subtractive_inverse (a b : Sedenion) : Prop :=
  (a - b = (0 : Sedenion)) ∧ (b - a = (0 : Sedenion))

-- Theorem: Every Sedenion `a` has a subtractive inverse `b` (namely, `a` itself).
theorem every_sedenion_has_subtractive_inverse :
  ∀ (a : Sedenion), ∃ (b : Sedenion), is_subtractive_inverse a b :=
by
  intro a      -- For any Sedenion a
  use a        -- We claim that 'a' itself is the subtractive inverse
  unfold is_subtractive_inverse
  constructor  -- We need to prove two things: (a - a = 0) AND (a - a = 0)
  · -- Prove a - a = 0
    exact sub_self a -- This lemma comes from AddGroup: a - a = a + (-a) = 0
  · -- Prove a - a = 0
    exact sub_self a


-- If `is_subtractive_inverse a b` and `is_subtractive_inverse a c`, does `b = c`?
theorem subtractive_inverse_is_unique_for_a :
  ∀ (a b c : Sedenion),
    is_subtractive_inverse a b → is_subtractive_inverse a c → b = c :=
by
  intros a b c h_ab h_ac
  unfold is_subtractive_inverse at h_ab h_ac
  cases h_ab with hab_1 hab_2
  cases h_ac with hac_1 hac_2
  -- From hab_1: a - b = 0  => a = b
  -- From hac_1: a - c = 0  => a = c
  -- Therefore b = a and c = a, so b = c.
  have a_eq_b : a = b := by
    rw [← sub_eq_zero] at hab_1 -- sub_eq_zero gives a - b = 0 ↔ a = b
    exact hab_1.symm
    -- Or more elementarily:
    -- calc a = a - 0       := by rw [sub_zero]
    --      _ = a - (a - b) := by rw [hab_2] -- No, this is b-a=0
    --      _ = b           := by sorry -- This way is harder.
    -- Alternative for a = b from a - b = 0:
    -- a - b = 0 => a + (-b) = 0. Add b to both sides: (a + (-b)) + b = 0 + b => a = b.
    -- In Lean:
    -- apply eq_of_sub_eq_zero hab_1
  

  rw [sub_eq_zero] at hab_1 -- hab_1 is now a = b
  rw [sub_eq_zero] at hac_1 -- hac_1 is now a = c
  rw [← hab_1, hac_1] -- Substitute b for a, then c for a. So b = c.
  -- rfl -- Should work if the rewrites are correct, or just `exact hab_1.trans hac_1.symm` if they were `b=a` `c=a`
  -- Corrected logic:
  -- hab_1 : a - b = 0  => a = b
  -- hac_1 : a - c = 0  => a = c

  -- From a = b, we have b = a.
  -- From a = c, we have a = c.
  -- So b = a and a = c implies b = c.
  exact (eq_of_sub_eq_zero hab_1).symm.trans (eq_of_sub_eq_zero hac_1)
