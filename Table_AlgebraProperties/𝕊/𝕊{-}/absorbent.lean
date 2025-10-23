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

def Sedenion.fromReal (r : ℝ) : Sedenion := fun _ => r
def s_zero  : Sedenion := 0
def s_one   : Sedenion := Sedenion.fromReal 1

/-
Absorbent Property for Subtraction:
An element 'z' is absorbing if a - z = z AND z - a = z for all 'a'.
We will show no such 'z' exists by showing neither condition can hold for a single 'z' for all 'a'.
-/

-- Definition: z is a right-absorbing element for subtraction
def is_right_absorbing_element_sub (z : Sedenion) : Prop :=
  ∀ (a : Sedenion), a - z = z

-- Definition: z is a left-absorbing element for subtraction
def is_left_absorbing_element_sub (z : Sedenion) : Prop :=
  ∀ (a : Sedenion), z - a = z

-- Theorem: There is no right-absorbing element for subtraction on Sedenions.
theorem no_right_absorbing_element_sub_for_sedenions :
  ¬ (∃ (z : Sedenion), is_right_absorbing_element_sub z) :=
by
  intro h_exists_z -- Assume for contradiction that such a z exists
  rcases h_exists_z with ⟨z_abs, h_z_is_absorbing⟩
  -- h_z_is_absorbing is: ∀ (a : Sedenion), a - z_abs = z_abs

  -- Step 1: If such a z_abs exists, it must be 0.
  have z_abs_must_be_zero : z_abs = s_zero := by
    specialize h_z_is_absorbing z_abs -- Test with a = z_abs
    -- h_z_is_absorbing z_abs is: z_abs - z_abs = z_abs
    rw [sub_self z_abs] at h_z_is_absorbing -- s_zero = z_abs
    exact h_z_is_absorbing.symm

  -- Step 2: Substitute z_abs = s_zero into the property and show a contradiction.
  -- If z_abs = s_zero, then the property becomes: ∀ (a : Sedenion), a - s_zero = s_zero
  -- This means ∀ (a : Sedenion), a = s_zero (since a - 0 = a).
  have all_a_are_zero : ∀ (a : Sedenion), a - s_zero = s_zero := by
    rw [← z_abs_must_be_zero] -- replace s_zero with z_abs
    exact h_z_is_absorbing
  
  -- From `a - s_zero = s_zero`, we get `a = s_zero`.
  -- This must hold for all 'a'. This is false.
  -- Let's pick a non-zero Sedenion, e.g., s_one.
  specialize all_a_are_zero s_one -- Test with a = s_one
  -- `all_a_are_zero s_one` is: s_one - s_zero = s_zero
  rw [sub_zero s_one] at all_a_are_zero -- s_one = s_zero
  
  have s_one_neq_s_zero : s_one ≠ s_zero := by
    intro h_eq
    let i₀ : Fin 16 := 0
    have comp_eq : s_one i₀ = s_zero i₀ := congr_fun h_eq i₀
    simp [s_one, s_zero, Sedenion.fromReal, Sedenion.zero_apply] at comp_eq -- 1 = 0
    linarith
  
  exact s_one_neq_s_zero all_a_are_zero

-- Theorem: There is no left-absorbing element for subtraction on Sedenions.
theorem no_left_absorbing_element_sub_for_sedenions :
  ¬ (∃ (z : Sedenion), is_left_absorbing_element_sub z) :=
by
  intro h_exists_z
  rcases h_exists_z with ⟨z_abs, h_z_is_absorbing⟩
  -- h_z_is_absorbing is: ∀ (a : Sedenion), z_abs - a = z_abs

  -- The property z_abs - a = z_abs implies z_abs + (-a) = z_abs.
  -- Adding -z_abs to both sides: (-z_abs + z_abs) + (-a) = -z_abs + z_abs
  -- So, 0 + (-a) = 0, which means -a = 0, so a = 0.
  -- This must hold for all 'a'. This is false.
 
  specialize h_z_is_absorbing s_one -- Test with a = s_one
  -- `h_z_is_absorbing s_one` is: z_abs - s_one = z_abs
  
  have s_one_must_be_zero : s_one = s_zero := by
    -- z_abs - s_one = z_abs
    -- z_abs + (-s_one) = z_abs
    -- (-s_one) = z_abs - z_abs  (by add_left_cancel or subtracting z_abs)
    -- (-s_one) = 0
    -- s_one = 0
    apply eq_zero_of_neg_eq_zero -- We want to show s_one = 0. Suffices to show -s_one = 0.
    apply eq_zero_of_add_left_eq_self h_z_is_absorbing -- if x + y = x then y = 0. Here x=z_abs, y=-s_one
                                                      -- h_z_is_absorbing is z_abs - s_one = z_abs, which is z_abs + (-s_one) = z_abs.
                                                      -- So -s_one = 0.

  have s_one_neq_s_zero : s_one ≠ s_zero := by -- (same proof as above)
    intro h_eq
    let i₀ : Fin 16 := 0
    have comp_eq : s_one i₀ = s_zero i₀ := congr_fun h_eq i₀
    simp [s_one, s_zero, Sedenion.fromReal, Sedenion.zero_apply] at comp_eq -- 1 = 0
    linarith
  
  exact s_one_neq_s_zero s_one_must_be_zero
