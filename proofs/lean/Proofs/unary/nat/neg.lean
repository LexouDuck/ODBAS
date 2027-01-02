import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Nat
import Odbas.Analysis
import Odbas.FarAway
import Odbas.Orbits
import Odbas.Steepness

/-! (ℕ, −…) -/

namespace unary.nat.neg
open Odbas

theorem well_defined : PartialUnary.WellDefined (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  by intro a b x y _ h k; omega

theorem closed : ¬ PartialUnary.Closed (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  fun h => by obtain ⟨x, h⟩ := h 1; omega

theorem has_fixed_point : PartialUnary.HasFixedPoint (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  ⟨0, rfl⟩

theorem identity : ¬ PartialUnary.Identity (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  fun h => by have := h 1; omega

theorem anti_identity : ¬ PartialUnary.AntiIdentity (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  fun h => h 0 rfl

theorem constant : ¬ PartialUnary.Constant (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  fun h => by have := (h 0 1 0).mp rfl; omega

theorem involutive : ¬ PartialUnary.Involutive (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  fun h => by obtain ⟨x, h, _⟩ := h 1; omega

theorem idempotent : PartialUnary.Idempotent (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  fun a v => ⟨fun ⟨x, h, k⟩ => by omega, fun h => ⟨0, by omega, by omega⟩⟩

theorem potent : PartialUnary.Potent (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  PartialUnary.potent_of_idempotent idempotent

theorem unipotent : ¬ PartialUnary.Unipotent (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  fun h => by obtain ⟨x, h, _⟩ := (h 0 1 0).mp ⟨0, rfl, rfl⟩; omega

theorem injective : PartialUnary.Injective (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  fun a b x h k => by omega

theorem surjective : ¬ PartialUnary.Surjective (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  fun h => by obtain ⟨x, h⟩ := h 1; omega

theorem increasing : PartialUnary.Increasing (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  fun a b x y h k _ => by omega

theorem decreasing : PartialUnary.Decreasing (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  fun a b x y h k _ => by omega

theorem strictly_increasing :
    PartialUnary.StrictlyIncreasing (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  fun a b x y h k _ => by omega

theorem strictly_decreasing :
    PartialUnary.StrictlyDecreasing (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  fun a b x y h k _ => by omega

theorem additive : PartialUnary.Additive (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  fun a b x y h k => by omega

theorem subadditive : PartialUnary.Subadditive (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  fun a b x y h k => ⟨0, by omega, by omega⟩

theorem multiplicative : PartialUnary.Multiplicative (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  fun a b x y h k => by
  obtain rfl : a = 0 := by omega
  obtain rfl : x = 0 := by omega
  simp

theorem continuous : PartialUnary.Continuous (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  ⟨id, fun a x h => by simp only [id]; omega, continuousOn_id⟩

theorem periodic : ¬ PartialUnary.Periodic (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  fun ⟨p, n, h⟩ => n <| by
  have : 0 + p + 0 = 0 := (h 0 0).mp rfl; omega

theorem has_unique_fixed_point :
    PartialUnary.HasUniqueFixedPoint (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  ⟨0, rfl, fun y h => by omega⟩

theorem eventually_periodic : PartialUnary.EventuallyPeriodic (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  Orbits.periodic fun a => Orbits.falls well_defined (fun _ => True) id (fun a x _ h => .inl (by omega)) a trivial

theorem exponential : PartialUnary.Exponential (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  fun _ _ _ _ h k => by simp at h k ⊢; simp [h, k]

theorem logarithmic : PartialUnary.Logarithmic (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  fun _ _ _ _ h k => by simp at h k ⊢; simp [h, k]

theorem extensive : PartialUnary.Extensive (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  fun a b h => by omega

theorem superadditive : PartialUnary.Superadditive (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  fun a b x y h k => ⟨0, by omega, by omega⟩

theorem bounded : PartialUnary.Bounded (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  ⟨0, 0, fun a x h => by omega⟩

theorem isometry : PartialUnary.Isometry (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  fun a b x y h k => by
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ x = 0 := by omega
  obtain ⟨rfl, rfl⟩ : b = 0 ∧ y = 0 := by omega
  rfl

theorem lipschitz : PartialUnary.Lipschitz (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  (isometry : PartialUnary.Isometry _) |> fun h => Steepness.lipschitz_of 1 zero_le_one fun a b x y p q => by
    rw [one_mul, dist_edist, dist_edist, h a b x y p q]

theorem vertically_asymptotic :
    ¬ PartialUnary.VerticallyAsymptotic (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  FarAway.discrete

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  FarAway.not_horizontal_nat (FarAway.nothing ((Filter.eventually_gt_atTop 0).mono fun a h x (e : a + x = 0) => by omega))

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => a + b = 0 : ℕ → ℕ → Prop) :=
  FarAway.not_oblique_nat (FarAway.nothing_slant ((Filter.eventually_gt_atTop 0).mono fun a h x (e : a + x = 0) => by omega))

end unary.nat.neg
