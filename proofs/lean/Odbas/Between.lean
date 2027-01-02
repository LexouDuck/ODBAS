import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Set.Infinite
import Odbas.Hypercomplex
import Odbas.LineFacts
import Odbas.Relations

/-! Which relations are locally finite: how many elements there can be between two others. -/

namespace Odbas.Between
open Endorelation
variable {S : Type*} {R : S → S → Prop}

/-- A list with all the elements of a set exists when the set is finite. -/
theorem iff_finite : LocallyFinite R ↔ ∀ a b, {x | R a x ∧ R x b}.Finite := by
  refine forall₂_congr fun a b => ⟨fun ⟨l, h⟩ => l.finite_toSet.subset fun x k => h x k.1 k.2, fun h => ?_⟩
  exact ⟨h.toFinset.toList, fun x p q => by simpa using ⟨p, q⟩⟩

theorem finite [Finite S] : LocallyFinite R := iff_finite.mpr fun _ _ => Set.toFinite _

/-- Endlessly many elements are between a and b. -/
theorem infinite {I : Type*} [Infinite I] (a b : S) (f : I → S) (inj : Function.Injective f)
    (h : ∀ i, R a (f i) ∧ R (f i) b) : ¬ LocallyFinite R := fun k =>
  Set.infinite_range_of_injective inj ((iff_finite.mp k a b).subset (Set.range_subset_iff.mpr h))

/-! ### ≠ -/

theorem ne [Infinite S] : ¬ LocallyFinite ((· ≠ ·) : S → S → Prop) :=
  (‹Infinite S›.nonempty).elim fun a =>
    have : Infinite ({a}ᶜ : Set S) := (Set.finite_singleton a).infinite_compl.to_subtype
    infinite a a (Subtype.val : ({a}ᶜ : Set S) → S) Subtype.val_injective fun i =>
      ⟨fun h => i.2 h.symm, fun h => i.2 h⟩

/-! ### Orders -/

section
variable [Preorder S] [LocallyFiniteOrder S]
theorem le : LocallyFinite ((· ≤ ·) : S → S → Prop) := iff_finite.mpr fun a b => Set.finite_Icc a b
theorem lt : LocallyFinite ((· < ·) : S → S → Prop) := iff_finite.mpr fun a b => Set.finite_Ioo a b
theorem ge : LocallyFinite ((· ≥ ·) : S → S → Prop) :=
  iff_finite.mpr fun a b => (Set.finite_Icc b a).subset fun _ h => ⟨h.2, h.1⟩
theorem gt : LocallyFinite ((· > ·) : S → S → Prop) :=
  iff_finite.mpr fun a b => (Set.finite_Ioo b a).subset fun _ h => ⟨h.2, h.1⟩
end

/-- For a part of a set with an order, such as the numbers other than 0. -/
theorem part {R : S → S → Prop} (h : LocallyFinite R) (p : S → Prop) :
    LocallyFinite (fun a b : {x // p x} => R a.1 b.1) := iff_finite.mpr fun a b =>
  ((iff_finite.mp h a.1 b.1).preimage Subtype.val_injective.injOn).subset fun _ h => h

theorem not_le [Preorder S] [DenselyOrdered S] {a b : S} (h : a < b) : ¬ LocallyFinite ((· ≤ ·) : S → S → Prop) :=
  fun k => Set.Icc_infinite h (iff_finite.mp k a b)
theorem not_ge [Preorder S] [DenselyOrdered S] {a b : S} (h : a < b) : ¬ LocallyFinite ((· ≥ ·) : S → S → Prop) :=
  fun k => Set.Icc_infinite h ((iff_finite.mp k b a).subset fun _ h => ⟨h.2, h.1⟩)

theorem not_part {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {p : K → Prop} {a b : K}
    (h : a < b) (all : ∀ x, a ≤ x → x ≤ b → p x) : ¬ LocallyFinite ((· ≤ ·) : {x // p x} → {x // p x} → Prop) := by
  have : Infinite (Set.Icc a b) := (Set.Icc_infinite h).to_subtype
  exact infinite ⟨a, all a le_rfl h.le⟩ ⟨b, all b h.le le_rfl⟩ (fun x : Set.Icc a b => ⟨x.1, all x.1 x.2.1 x.2.2⟩)
    (fun _ _ h => by simpa [Subtype.ext_iff] using h) fun x => x.2
theorem not_units {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ¬ LocallyFinite ((· ≤ ·) : Kˣ → Kˣ → Prop) := by
  have : Infinite (Set.Icc (1 : K) 2) := (Set.Icc_infinite one_lt_two).to_subtype
  have pos (x : Set.Icc (1 : K) 2) : x.1 ≠ 0 := (zero_lt_one.trans_le x.2.1).ne'
  exact infinite 1 (Units.mk0 2 two_ne_zero) (fun x : Set.Icc (1 : K) 2 => Units.mk0 x.1 (pos x))
    (fun _ _ h => by simpa [Subtype.ext_iff, Units.ext_iff] using h) fun x => x.2

/-! ### Steps by a real number -/

section
variable {A : Type*} [AddCommGroup A] [Module ℝ A] [One A] [NeZero (1 : A)]
theorem step (n : ℕ) : 1 ≤ 1 + (1 : ℝ) / (n + 1) ∧ 1 + (1 : ℝ) / (n + 1) ≤ 2 := by
  have : (0 : ℝ) < n + 1 := by positivity
  have k : (1 : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one this]; linarith [n.cast_nonneg (α := ℝ)]
  have : (0 : ℝ) < 1 / (n + 1) := by positivity
  constructor <;> linarith
theorem step_injective {m n : ℕ} (h : 1 + (1 : ℝ) / (m + 1) = 1 + 1 / (n + 1)) : m = n := by
  have h := add_left_cancel h; rw [one_div, one_div, inv_inj] at h; simpa using h
theorem real_ne_zero {r : ℝ} (h : r ≠ 0) : r • (1 : A) ≠ 0 := fun k => (smul_ne_zero h one_ne_zero) k
theorem real_le {a b : ℝ} (h : a ≤ b) : RealStep.le (a • 1 : A) (b • 1) :=
  ⟨b - a, sub_nonneg.mpr h, by rw [← add_smul, add_sub_cancel]⟩

/-- From 1 to 2, in a part of the numbers that contains all the real numbers other than 0. -/
theorem not_step {S : Type*} (f : S → A) (g : ∀ r : ℝ, r ≠ 0 → ∃ x, f x = r • 1) :
    ¬ LocallyFinite (fun a b : S => RealStep.le (f a) (f b)) := by
  obtain ⟨a, ha⟩ := g 1 one_ne_zero
  obtain ⟨b, hb⟩ := g 2 two_ne_zero
  choose c hc using fun n : ℕ => g (1 + 1 / (n + 1)) (by linarith [step n])
  refine infinite a b c (fun m n h => ?_) fun n => ?_
  · have := congrArg f h; rw [hc, hc] at this
    exact step_injective (smul_left_injective ℝ one_ne_zero this)
  · rw [ha, hb, hc]; exact ⟨real_le (step n).1, real_le (step n).2⟩
end

/-- The same relation, read from the right to the left. -/
theorem conv (h : ¬ LocallyFinite R) : ¬ LocallyFinite (fun a b => R b a) := fun k =>
  h (iff_finite.mpr fun a b => (iff_finite.mp k b a).subset fun _ h => ⟨h.2, h.1⟩)

end Odbas.Between

/-! ### Lines -/

namespace Odbas.Lines
open Endorelation Line
noncomputable section
variable {κ : ℝ} {S : Type} {R' : S → S → Prop} {R : Line κ → Line κ → Prop}

/-- A line has endlessly many others in relation with it, which are not each other's reverse. -/
theorem Model.not_locallyFinite (m : Model R' R) (f : ℕ → Line κ)
    (inj : ∀ i j, f i = f j ∨ f i = (f j).reverse → i = j) (h : ∀ i, R (east : Line κ) (f i)) : ¬ LocallyFinite R' :=
  Between.infinite (m.of east) (m.of east) (m.of ∘ f) (fun i j e => inj i j (m.same _ _ e)) fun i =>
    ⟨(m.rel _ _).mpr (h i), (m.rel _ _).mpr (m.comm _ _ (h i))⟩

private theorem pos (n : ℕ) : (0 : ℝ) < 1 + ((n : ℝ) + 2) ^ 2 := by positivity
/-- Lines that are oblique to the line `east`: the cosines go from 3/5 to 1. -/
def acutes (n : ℕ) : Line κ := flat (1 - 2 / (1 + ((n : ℝ) + 2) ^ 2)) (2 * (n + 2) / (1 + ((n : ℝ) + 2) ^ 2)) (by
  have := (pos n).ne'; field_simp; ring)
theorem acutes_dot (n : ℕ) : (east : Line κ).dot (acutes n) = 1 - 2 / (1 + ((n : ℝ) + 2) ^ 2) := by
  simp [dot, acutes, flat]
theorem acutes_acute (n : ℕ) : Acute (east : Line κ) (acutes n) := by
  rw [Acute, acutes_dot]
  have : 2 / (1 + ((n : ℝ) + 2) ^ 2) < 1 := by rw [div_lt_one (pos n)]; nlinarith [n.cast_nonneg (α := ℝ)]
  have : 0 < 2 / (1 + ((n : ℝ) + 2) ^ 2) := div_pos two_pos (pos n)
  constructor <;> linarith
theorem acutes_injective (i j : ℕ) (h : (1 : ℝ) - 2 / (1 + ((i : ℝ) + 2) ^ 2) = 1 - 2 / (1 + ((j : ℝ) + 2) ^ 2)) : i = j := by
  have h : (2 : ℝ) / (1 + ((i : ℝ) + 2) ^ 2) = 2 / (1 + ((j : ℝ) + 2) ^ 2) := by linarith
  rw [div_eq_div_iff (pos i).ne' (pos j).ne'] at h
  have h : ((i : ℝ) + 2) ^ 2 = ((j : ℝ) + 2) ^ 2 := by linarith
  have := (sq_eq_sq₀ (by positivity) (by positivity)).mp h
  exact_mod_cast add_right_cancel this
theorem acutes_apart (i j : ℕ) (h : (acutes i : Line κ) = acutes j ∨ acutes i = (acutes j : Line κ).reverse) : i = j := by
  rcases h with h | h
  · have := congrArg Line.x h; exact acutes_injective i j this
  · have := congrArg Line.x h
    have a := (acutes_acute (κ := κ) i).1; have b := (acutes_acute (κ := κ) j).1
    rw [acutes_dot] at a b
    simp only [acutes, flat, reverse] at this; linarith
theorem acutes_oblique (n : ℕ) : Oblique (east : Line κ) (acutes n) := by
  have ⟨p, q⟩ := acutes_acute (κ := κ) n; exact ⟨p.ne', by nlinarith⟩
theorem acutes_npar (n : ℕ) : NotParallel (east : Line κ) (acutes n) := (acutes_oblique n).2.ne
theorem acutes_nultra (n : ℕ) : NotUltraparallel (east : Line κ) (acutes n) := not_lt.mpr (acutes_oblique n).2.le

/-- Lines at an obtuse angle. -/
def obtuses (n : ℕ) : Line κ := (acutes n).reverse
theorem obtuses_obtuse (n : ℕ) : Obtuse (east : Line κ) (obtuses n) := by
  have ⟨p, q⟩ := acutes_acute (κ := κ) n
  rw [Obtuse, obtuses, dot_reverse]; constructor <;> linarith
theorem obtuses_apart (i j : ℕ) (h : (obtuses i : Line κ) = obtuses j ∨ obtuses i = (obtuses j : Line κ).reverse) : i = j :=
  acutes_apart (κ := κ) i j (h.imp (fun h => by have := congrArg reverse h; rwa [obtuses, obtuses, reverse_reverse, reverse_reverse] at this)
    fun h => by have := congrArg reverse h; rwa [obtuses, obtuses, reverse_reverse, reverse_reverse] at this)

/-- Euclidean: the lines parallel to `east`, and perpendicular to it. -/
def parallels (n : ℕ) : Line 0 := ⟨1, 0, n, by norm_num⟩
def crossings (n : ℕ) : Line 0 := ⟨0, 1, n, by norm_num⟩
theorem parallels_par (n : ℕ) : Parallel east (parallels n) := by norm_num [Parallel, dot, parallels, flat]
theorem crossings_perp (n : ℕ) : Perpendicular east (crossings n) := by norm_num [Perpendicular, dot, crossings, flat]
theorem parallels_apart (i j : ℕ) (h : parallels i = parallels j ∨ parallels i = (parallels j).reverse) : i = j := by
  rcases h with h | h
  · exact Nat.cast_injective (congrArg Line.z h)
  · have := congrArg Line.x h; norm_num [parallels, reverse] at this
theorem crossings_apart (i j : ℕ) (h : crossings i = crossings j ∨ crossings i = (crossings j).reverse) : i = j := by
  rcases h with h | h
  · exact Nat.cast_injective (congrArg Line.z h)
  · have := congrArg Line.y h; norm_num [crossings, reverse] at this

/-- Elliptic: the lines perpendicular to `east`, which all go through one point. -/
def through (n : ℕ) : Line 1 := ⟨0, (acutes n : Line 1).x, (acutes n : Line 1).y, by
  have := (acutes n : Line 1).unit; simp only [acutes, flat] at this ⊢; linarith⟩
theorem through_perp (n : ℕ) : Perpendicular east (through n) := by simp [Perpendicular, dot, through, flat]
theorem through_apart (i j : ℕ) (h : through i = through j ∨ through i = (through j).reverse) : i = j := by
  have e (n : ℕ) : (through n).y = 1 - 2 / (1 + ((n : ℝ) + 2) ^ 2) := rfl
  have p (n : ℕ) : 0 < (through n).y := by have := (acutes_acute (κ := 1) n).1; rwa [acutes_dot, ← e] at this
  rcases h with h | h
  · have := congrArg Line.y h; exact acutes_injective i j this
  · have h := congrArg Line.y h; have h : (through i).y = -(through j).y := h; linarith [p i, p j]

/-- Hyperbolic: (t + 1/t)/2 and (t − 1/t)/2, whose squares have the difference 1. -/
private theorem one (n : ℕ) : ((((n : ℝ) + 2) + 1 / (n + 2)) / 2) * ((((n : ℝ) + 2) + 1 / (n + 2)) / 2)
    - ((((n : ℝ) + 2) - 1 / (n + 2)) / 2) * ((((n : ℝ) + 2) - 1 / (n + 2)) / 2) = 1 := by
  have : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring
private theorem large (n : ℕ) : 1 < (((n : ℝ) + 2) + 1 / (n + 2)) / 2 := by
  have : (0 : ℝ) < 1 / (n + 2) := by positivity
  linarith [n.cast_nonneg (α := ℝ)]
private theorem both (i j : ℕ) (h : (((i : ℝ) + 2) + 1 / (i + 2)) / 2 = (((j : ℝ) + 2) + 1 / (j + 2)) / 2)
    (k : (((i : ℝ) + 2) - 1 / (i + 2)) / 2 = (((j : ℝ) + 2) - 1 / (j + 2)) / 2) : i = j := by
  have : (i : ℝ) = j := by linarith
  exact_mod_cast this
def afar (n : ℕ) : Line (-1) := ⟨(((n : ℝ) + 2) + 1 / (n + 2)) / 2, 0, (((n : ℝ) + 2) - 1 / (n + 2)) / 2, by linear_combination one n⟩
def across (n : ℕ) : Line (-1) := ⟨0, (((n : ℝ) + 2) + 1 / (n + 2)) / 2, (((n : ℝ) + 2) - 1 / (n + 2)) / 2, by linear_combination one n⟩
def limits (n : ℕ) : Line (-1) := ⟨1, n, n, by ring⟩
theorem afar_ultra (n : ℕ) : Ultraparallel east (afar n) := by
  have : (east : Line (-1)).dot (afar n) = (((n : ℝ) + 2) + 1 / (n + 2)) / 2 := by simp [dot, afar, flat]
  rw [Ultraparallel, this]; nlinarith [large n]
theorem across_perp (n : ℕ) : Perpendicular east (across n) := by simp [Perpendicular, dot, across, flat]
theorem limits_par (n : ℕ) : Parallel east (limits n) := by simp [Parallel, dot, limits, flat]
theorem afar_apart (i j : ℕ) (h : afar i = afar j ∨ afar i = (afar j).reverse) : i = j := by
  rcases h with h | h
  · exact both i j (congrArg Line.x h) (congrArg Line.z h)
  · have h := congrArg Line.x h; have h : (((i : ℝ) + 2) + 1 / (i + 2)) / 2 = -((((j : ℝ) + 2) + 1 / (j + 2)) / 2) := h
    linarith [large i, large j]
theorem across_apart (i j : ℕ) (h : across i = across j ∨ across i = (across j).reverse) : i = j := by
  rcases h with h | h
  · exact both i j (congrArg Line.y h) (congrArg Line.z h)
  · have h := congrArg Line.y h; have h : (((i : ℝ) + 2) + 1 / (i + 2)) / 2 = -((((j : ℝ) + 2) + 1 / (j + 2)) / 2) := h
    linarith [large i, large j]
theorem limits_apart (i j : ℕ) (h : limits i = limits j ∨ limits i = (limits j).reverse) : i = j := by
  rcases h with h | h
  · exact Nat.cast_injective (congrArg Line.z h)
  · have := congrArg Line.x h; norm_num [limits, reverse] at this

end
end Odbas.Lines
