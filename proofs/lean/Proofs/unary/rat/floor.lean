import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Bounds
import Odbas.FarAway
import Odbas.Functions
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℚ, ⌊…⌋) -/

namespace unary.rat.floor
open Odbas

theorem closed : Odbas.Unary.Closed (fun x : ℚ => (⌊x⌋ : ℚ)) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Odbas.Unary.HasFixedPoint (fun x : ℚ => (⌊x⌋ : ℚ)) := ⟨0, by norm_num⟩

theorem identity : ¬ Odbas.Unary.Identity (fun x : ℚ => (⌊x⌋ : ℚ)) :=
  fun h => by have := h (1/2); norm_num at this

theorem constant : ¬ Odbas.Unary.Constant (fun x : ℚ => (⌊x⌋ : ℚ)) :=
  fun h => by have := h 0 1; norm_num at this

theorem idempotent : Odbas.Unary.Idempotent (fun x : ℚ => (⌊x⌋ : ℚ)) := fun a => by simp

theorem unipotent : ¬ Odbas.Unary.Unipotent (fun x : ℚ => (⌊x⌋ : ℚ)) :=
  fun h => by have := h 0 1; norm_num at this

theorem well_defined : Odbas.Unary.WellDefined (fun x : ℚ => (⌊x⌋ : ℚ)) := fun _ _ h => by rw [h]

theorem increasing : Odbas.Unary.Increasing (fun x : ℚ => (⌊x⌋ : ℚ)) :=
  fun a b h => by beta_reduce; exact_mod_cast Int.floor_mono h

theorem decreasing : ¬ Odbas.Unary.Decreasing (fun x : ℚ => (⌊x⌋ : ℚ)) :=
  fun h => by have := h 0 1; norm_num at this

theorem even : ¬ Odbas.Unary.Even (fun x : ℚ => (⌊x⌋ : ℚ)) :=
  fun h => by have := h 1; norm_num at this

theorem odd : ¬ Odbas.Unary.Odd (fun x : ℚ => (⌊x⌋ : ℚ)) :=
  fun h => by have := h (1/2); norm_num at this

theorem additive : ¬ Odbas.Unary.Additive (fun x : ℚ => (⌊x⌋ : ℚ)) :=
  fun h => by have := h (1/2) (1/2); norm_num at this

theorem multiplicative : ¬ Odbas.Unary.Multiplicative (fun x : ℚ => (⌊x⌋ : ℚ)) :=
  fun h => by have := h (1/2) 2; norm_num at this

theorem subadditive : ¬ Odbas.Unary.Subadditive (fun x : ℚ => (⌊x⌋ : ℚ)) :=
  fun h => by have := h (1/2) (1/2); norm_num at this

theorem convex : ¬ Odbas.Unary.Convex (fun x : ℚ => (⌊x⌋ : ℚ)) :=
  fun h => by have := h (1/2) (3/2) (1/2); norm_num at this

theorem continuous : ¬ Odbas.Unary.Continuous (fun x : ℚ => (⌊x⌋ : ℚ)) :=
  Odbas.Functions.jump_below (fun _ => 0) (a := 1) one_pos
    (fun x h g => by simp [Int.floor_eq_zero_iff.mpr ⟨h.le, g⟩]) continuous_const (by norm_num)

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint (fun x : ℚ => (⌊x⌋ : ℚ)) :=
  Twice.two 0 1 (by simp) (by simp) (zero_ne_one)

theorem exponential : ¬ Unary.Exponential (fun x : ℚ => (⌊x⌋ : ℚ)) :=
  SumsProducts.not_exponential (by simp) (1) (by simp)

theorem extensive : ¬ Unary.Extensive (fun x : ℚ => (⌊x⌋ : ℚ)) :=
  fun h => by have := h (3 / 2); norm_num at this

theorem superadditive : Unary.Superadditive (fun x : ℚ => (⌊x⌋ : ℚ)) :=
  fun a b => by
  show (⌊a⌋ : ℚ) + (⌊b⌋ : ℚ) ≤ (⌊a + b⌋ : ℚ)
  exact_mod_cast Int.le_floor_add a b

theorem bounded : ¬ Unary.Bounded (fun x : ℚ => (⌊x⌋ : ℚ)) :=
  Bounds.not_bounded fun n => ⟨((⌈n⌉₊ + 1 : ℕ) : ℚ), by
    have l : n < ((⌈n⌉₊ + 1 : ℕ) : ℚ) := (Nat.le_ceil n).trans_lt (by push_cast; linarith)
    exact l.trans_eq (by simp)⟩

theorem concave : ¬ Unary.Concave (fun x : ℚ => (⌊x⌋ : ℚ)) :=
  fun h => by
  have h := h 0 1 (1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num at h

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun x : ℚ => (⌊x⌋ : ℚ)) :=
  FarAway.modest_total 0 1 fun a => by
  rw [Rat.dist_eq]; exact_mod_cast abs_le.mpr ⟨by linarith [Int.lt_floor_add_one a], by linarith [Int.floor_le a]⟩

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic (fun x : ℚ => (⌊x⌋ : ℚ)) :=
  FarAway.total_o (FarAway.not_oblique_rat
    (FarAway.steps_on (by norm_num : (1 / 2 : ℚ) ≠ 0) (Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id) (fun n => n) (fun n => n)
      (FarAway.up fun n => by linarith) (fun n => by
        have : ⌊(n : ℚ)⌋ = n := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
        simp only [PartialUnary.graph, this]; push_cast; rfl) fun n => by
        have : ⌊(n + 1 / 2 : ℚ)⌋ = n := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
        simp only [PartialUnary.graph, this]; push_cast; rfl)
    (FarAway.steps_on (by norm_num : (1 / 2 : ℚ) ≠ 0) (Filter.tendsto_atBot_add_const_right _ _ Filter.tendsto_id) (fun n => -n) (fun n => -n)
      (FarAway.down fun n => by linarith) (fun n => by
        have : ⌊(-n : ℚ)⌋ = -n := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
        simp only [PartialUnary.graph, this]; push_cast; rfl) fun n => by
        have : ⌊(-n + 1 / 2 : ℚ)⌋ = -n := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
        simp only [PartialUnary.graph, this]; push_cast; rfl))

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (fun x : ℚ => (⌊x⌋ : ℚ)) :=
  FarAway.total_h (FarAway.not_horizontal_rat
    (FarAway.flees_on FarAway.rat (fun n => n) (fun n => n) (FarAway.up fun n => le_rfl) (fun n => by simp [PartialUnary.graph]) fun n => by simp)
    (FarAway.flees_on FarAway.rat (fun n => -n) (fun n => -n) (FarAway.down fun n => le_rfl) (fun n => by
        have : ⌊(-n : ℚ)⌋ = -n := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
        simp only [PartialUnary.graph, this]; push_cast; rfl) fun n => by simp))

end unary.rat.floor
