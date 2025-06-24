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
Cancellative Property for Subtraction:
1. Left Cancellativity:  a - b = a - c → b = c
2. Right Cancellativity: b - a = c - a → b = c
-/

-- Definition: Subtraction is left cancellative
def subtraction_is_left_cancellative_prop : Prop :=
  ∀ (a b c : Sedenion), (a - b = a - c) → (b = c)

-- Definition: Subtraction is right cancellative
def subtraction_is_right_cancellative_prop : Prop :=
  ∀ (a b c : Sedenion), (b - a = c - a) → (b = c)

-- Theorem: Subtraction IS left cancellative for Sedenions.
theorem subtraction_is_left_cancellative_for_sedenions :
  subtraction_is_left_cancellative_prop :=
by
  intros a b c -- For any Sedenions a, b, c
  intro h_eq     -- Assume a - b = a - c
  -- Goal is b = c
  -- a - b = a + (-b)
  -- a - c = a + (-c)
  -- So, a + (-b) = a + (-c)
  -- By add_left_cancel (since Sedenions are an AddGroup), we get -b = -c.
  -- Then, by neg_inj (if -x = -y then x = y), we get b = c.

  have h_add_neg : a + (-b) = a + (-c) := by
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] -- Rewrite both sides of h_eq
    exact h_eq
  
  have h_neg_b_eq_neg_c : -b = -c :=
    add_left_cancel h_add_neg
  
  exact neg_inj.mp h_neg_b_eq_neg_c -- neg_inj is Iff, .mp gets the → direction

theorem subtraction_is_left_cancellative_for_sedenions_v2 :
  subtraction_is_left_cancellative_prop :=
by
  intros a b c h_eq
  -- a - b = a - c
  -- (-a) + (a - b) = (-a) + (a - c)
  -- (-a + a) - b = (-a + a) - c
  -- 0 - b = 0 - c
  -- -b = -c
  -- b = c
  apply neg_inj.mp
  apply eq_of_sub_eq_sub_left h_eq -- if a - b = a - c then -b = -c (this might not be a direct lemma)
  -- Let's do it step-by-step from a + (-b) = a + (-c)
  rw [sub_eq_add_neg, sub_eq_add_neg] at h_eq
  exact neg_inj.mp (add_left_cancel h_eq)

theorem subtraction_is_right_cancellative_for_sedenions :
  subtraction_is_right_cancellative_prop :=
by
  intros a b c -- For any Sedenions a, b, c (note: my 'a' here is the 'cancellee')
               -- To match the prop: intros b_el c_el a_el ... h_eq
               -- Let's rename for clarity to match the prop `b-a = c-a -> b=c`
  intros B C A
  intro h_eq     -- Assume B - A = C - A
  -- Goal is B = C
  -- B - A = B + (-A)
  -- C - A = C + (-A)
  -- So, B + (-A) = C + (-A)
  -- By add_right_cancel (since Sedenions are an AddGroup), we get B = C.

  have h_add_neg : B + (-A) = C + (-A) := by
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] -- Rewrite both sides of h_eq
    exact h_eq
  
  exact add_right_cancel h_add_neg

-- Simpler proof for right cancellativity using existing `sub_right_inj`
theorem subtraction_is_right_cancellative_for_sedenions_v2 :
  subtraction_is_right_cancellative_prop :=
by
  intros b c a h_eq -- Renamed to directly match (b-a = c-a -> b=c)
  rw [sub_eq_add_neg, sub_eq_add_neg] at h_eq
  exact add_right_cancel h_eq
