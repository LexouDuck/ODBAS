import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Bounds
import Odbas.FarAway
import Odbas.Functions
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, ⌊…⌋) -/

namespace unary.real.floor
open Odbas

theorem closed : Odbas.Unary.Closed (fun x : ℝ => (⌊x⌋ : ℝ)) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Odbas.Unary.HasFixedPoint (fun x : ℝ => (⌊x⌋ : ℝ)) := ⟨0, by norm_num⟩

theorem identity : ¬ Odbas.Unary.Identity (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  fun h => by have := h (1/2); norm_num at this

theorem constant : ¬ Odbas.Unary.Constant (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  fun h => by have := h 0 1; norm_num at this

theorem idempotent : Odbas.Unary.Idempotent (fun x : ℝ => (⌊x⌋ : ℝ)) := fun a => by simp

theorem unipotent : ¬ Odbas.Unary.Unipotent (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  fun h => by have := h 0 1; norm_num at this

theorem well_defined : Odbas.Unary.WellDefined (fun x : ℝ => (⌊x⌋ : ℝ)) := fun _ _ h => by rw [h]

theorem increasing : Odbas.Unary.Increasing (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  fun a b h => by beta_reduce; exact_mod_cast Int.floor_mono h

theorem decreasing : ¬ Odbas.Unary.Decreasing (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  fun h => by have := h 0 1; norm_num at this

theorem even : ¬ Odbas.Unary.Even (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  fun h => by have := h 1; norm_num at this

theorem odd : ¬ Odbas.Unary.Odd (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  fun h => by have := h (1/2); norm_num at this

theorem additive : ¬ Odbas.Unary.Additive (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  fun h => by have := h (1/2) (1/2); norm_num at this

theorem multiplicative : ¬ Odbas.Unary.Multiplicative (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  fun h => by have := h (1/2) 2; norm_num at this

theorem subadditive : ¬ Odbas.Unary.Subadditive (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  fun h => by have := h (1/2) (1/2); norm_num at this

theorem convex : ¬ Odbas.Unary.Convex (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  fun h => by have := h (1/2) (3/2) (1/2); norm_num at this

theorem continuous : ¬ Odbas.Unary.Continuous (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  Odbas.Functions.jump_below (fun _ => 0) (a := 1) one_pos
    (fun x h g => by simp [Int.floor_eq_zero_iff.mpr ⟨h.le, g⟩]) continuous_const (by norm_num)

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  Twice.two 0 1 (by simp) (by simp) (zero_ne_one)

theorem exponential : ¬ Unary.Exponential (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  SumsProducts.not_exponential (by simp) (1) (by simp)

theorem extensive : ¬ Unary.Extensive (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  fun h => by have := h (3 / 2); norm_num at this

theorem superadditive : Unary.Superadditive (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  fun a b => by
  show (⌊a⌋ : ℝ) + (⌊b⌋ : ℝ) ≤ (⌊a + b⌋ : ℝ)
  exact_mod_cast Int.le_floor_add a b

theorem bounded : ¬ Unary.Bounded (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  Bounds.not_bounded fun n => ⟨((⌈n⌉₊ + 1 : ℕ) : ℝ), by
    have l : n < ((⌈n⌉₊ + 1 : ℕ) : ℝ) := (Nat.le_ceil n).trans_lt (by push_cast; linarith)
    exact l.trans_eq (by simp)⟩

theorem concave : ¬ Unary.Concave (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  fun h => by
  have h := h 0 1 (1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num at h

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  FarAway.modest_total 0 1 fun a => by
  rw [Real.dist_eq]; exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one a], by linarith [Int.floor_le a]⟩

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  FarAway.total_o (FarAway.not_oblique_real
    (FarAway.steps_on (by norm_num : (1 / 2 : ℝ) ≠ 0) (Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id) (fun n => n) (fun n => n)
      (FarAway.up fun n => by linarith) (fun n => by
        have : ⌊(n : ℝ)⌋ = n := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
        simp only [PartialUnary.graph, this]; push_cast; rfl) fun n => by
        have : ⌊(n + 1 / 2 : ℝ)⌋ = n := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
        simp only [PartialUnary.graph, this]; push_cast; rfl)
    (FarAway.steps_on (by norm_num : (1 / 2 : ℝ) ≠ 0) (Filter.tendsto_atBot_add_const_right _ _ Filter.tendsto_id) (fun n => -n) (fun n => -n)
      (FarAway.down fun n => by linarith) (fun n => by
        have : ⌊(-n : ℝ)⌋ = -n := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
        simp only [PartialUnary.graph, this]; push_cast; rfl) fun n => by
        have : ⌊(-n + 1 / 2 : ℝ)⌋ = -n := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
        simp only [PartialUnary.graph, this]; push_cast; rfl))

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  FarAway.total_h (FarAway.not_horizontal_real
    (FarAway.flees_on FarAway.self (fun n => n) (fun n => n) (FarAway.up fun n => le_rfl) (fun n => by simp [PartialUnary.graph]) fun n => by simp)
    (FarAway.flees_on FarAway.self (fun n => -n) (fun n => -n) (FarAway.down fun n => le_rfl) (fun n => by
        have : ⌊(-n : ℝ)⌋ = -n := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
        simp only [PartialUnary.graph, this]; push_cast; rfl) fun n => by simp))

end unary.real.floor
