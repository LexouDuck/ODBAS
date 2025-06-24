import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Defs


abbrev Sedenion := Fin 16 → ℝ

instance : Add Sedenion := ⟨fun a b i => a i + b i⟩
instance : Zero Sedenion := ⟨fun _ => 0⟩
instance : Neg Sedenion := ⟨fun a i => - (a i)⟩
instance : Sub Sedenion := ⟨fun a b => a + (-b)⟩

@[simp] lemma Sedenion.add_apply (a b : Sedenion) (i : Fin 16) : (a + b) i = a i + b i := rfl
@[simp] lemma Sedenion.zero_apply (i : Fin 16) : (0 : Sedenion) i = 0 := rfl
@[simp] lemma Sedenion.neg_apply (a : Sedenion) (i : Fin 16) : (-a) i = -(a i) := rfl
@[simp] lemma Sedenion.sub_apply (a b : Sedenion) (i : Fin 16) : (a - b) i = a i - b i := by
  simp [Sub.sub, Add.add, Neg.neg]

def Sedenion.fromReal (r : ℝ) : Sedenion := fun _ => r

def s_one : Sedenion := Sedenion.fromReal 1
def s_zero : Sedenion := 0 -- Uses the Zero instance

/-
Unital Property:
We are looking for an identity element 'e' for subtraction '-'.
A right identity 'e_R' satisfies: a - e_R = a for all a.
A left identity 'e_L' satisfies: e_L - a = a for all a.
For the operation to be "unital", ideally e_R = e_L.
-/


def has_right_identity_sub (op_identity : Sedenion) : Prop :=
  ∀ (a : Sedenion), a - op_identity = a


def has_left_identity_sub (op_identity : Sedenion) : Prop :=
  ∀ (a : Sedenion), op_identity - a = a

-- Theorem: The zero Sedenion is a right identity for subtraction.
theorem zero_is_right_identity_sub : has_right_identity_sub (0 : Sedenion) :=
by
  intro a -- For all a
  unfold has_right_identity_sub -- Not strictly needed here as `zero_is_right_identity_sub` already unfolds it
  -- We need to show a - 0 = a
  ext i -- Show equality component-wise
  simp [Sedenion.sub_apply, Sedenion.zero_apply] -- (a - 0) i = a i - 0 i = a i - 0
  rw [sub_zero (a i)] -- a i - 0 = a i
  -- Goal is a i = a i, which is true by rfl (implicitly handled by simp or rw)


-- Theorem: There is NO (single) left identity for subtraction in Sedenions.
theorem no_left_identity_sub : ¬ (∃ (e : Sedenion), has_left_identity_sub e) :=
by
  intro h_exists -- Assume there exists such an e, `h_exists : ∃ e, has_left_identity_sub e`
  rcases h_exists with ⟨e, h_e_is_left_id⟩
  -- `h_e_is_left_id : has_left_identity_sub e`, which means `∀ a, e - a = a`

  -- Step 1: Show that if such an `e` exists, it must be 0.
  have e_must_be_zero : e = (0 : Sedenion) := by
    specialize h_e_is_left_id (0 : Sedenion) -- Test with a = 0: e - 0 = 0
    -- `h_e_is_left_id (0 : Sedenion)` is `e - 0 = 0`
    ext i
    have comp_eq : (e - (0 : Sedenion)) i = (0 : Sedenion) i :=
      congr_fun (h_e_is_left_id (0 : Sedenion)) i
    simp at comp_eq -- Simplifies (e - 0) i to e i, and 0 i to 0. So, e i = 0.
    exact comp_eq -- Since e i = 0 for all i, e = 0.


  let a_nonzero := s_one
  have h_specific_case : (0 : Sedenion) - a_nonzero = a_nonzero := by
    rw [← e_must_be_zero] -- Replace 0 with e
    exact h_e_is_left_id a_nonzero -- Apply the general property of e

  -- `h_specific_case` is now `-s_one = s_one`.
  -- This implies `s_one + s_one = 0`, or `2 * s_one = 0`.
  -- Since s_one is `Sedenion.fromReal 1`, this implies `Sedenion.fromReal 2 = 0`.
  -- This is a contradiction.

  have s_one_not_zero : s_one ≠ (0 : Sedenion) := by
    intro h_eq_zero -- Assume s_one = 0
    let i₀ : Fin 16 := 0 -- Pick an arbitrary index
    have comp_s_one_zero : s_one i₀ = (0 : Sedenion) i₀ := by rw [h_eq_zero]
    simp [s_one, Sedenion.fromReal, Sedenion.zero_apply] at comp_s_one_zero -- 1 = 0
    linarith -- Derives contradiction from 1 = 0

  -- From `-s_one = s_one`, we show `s_one = 0`, which contradicts `s_one_not_zero`.
  have s_one_must_be_zero_from_prop : s_one = (0 : Sedenion) := by
    ext i
    have comp_eq : (-(s_one)) i = s_one i := congr_fun h_specific_case i
    simp [Sedenion.neg_apply, Sedenion.fromReal, Sedenion.zero_apply] at comp_eq -- -(1) = 1 => -1 = 1
    linarith -- From -1 = 1, linarith deduces 2=0, a contradiction. Or 2 * (s_one i) = 0 => s_one i = 0.
             -- If `comp_eq` is `-(s_one i) = s_one i`, then `2 * (s_one i) = 0`. Since `s_one i = 1`, this gives `2*1=0`, contradiction.
             -- To prove `s_one i = 0` from `-(s_one i) = s_one i`:
             -- `0 = s_one i + s_one i`. If `s_one i` is a real number, this implies `s_one i = 0`.
    exact comp_eq -- If `linarith` is used on `-(s_one i) = s_one i`, it should prove `s_one i = 0`.


  exact s_one_not_zero s_one_must_be_zero_from_prop
