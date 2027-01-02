import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Odbas.PartialUnary
import Odbas.Unary

/-! What happens when a function is done again and again: a, f(a), f(f(a))… It is eventually periodic when this
always ends up going round, or leaving the elements for which f is defined. -/

namespace Odbas.Orbits
variable {S : Type*}

/-! ### Never the same one twice -/

theorem total {f : S → S} (x : ℕ → S) (h : ∀ n, f (x n) = x (n + 1)) (inj : Function.Injective x) :
    ¬ Unary.EventuallyPeriodic f := fun k => by
  obtain ⟨m, n, k⟩ := k (x 0)
  have e : ∀ n, Unary.power f (x 0) n = x n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [← h, ← ih]
  rw [e, e] at k; have := inj k; omega
theorem «partial» {f : S → S → Prop} (w : PartialUnary.WellDefined f) (x : ℕ → S) (h : ∀ n, f (x n) (x (n + 1)))
    (inj : Function.Injective x) : ¬ PartialUnary.EventuallyPeriodic f := fun k => by
  obtain ⟨m, n, k⟩ := k (x 0)
  have e : ∀ n, PartialUnary.Power f (x 0) n (x n) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact ⟨_, ih, h n⟩
  have only : ∀ n v, PartialUnary.Power f (x 0) n v → v = x n := fun n => by
    induction n with
    | zero => exact fun _ h => h
    | succ n ih => rintro v ⟨y, p, q⟩; exact w _ _ _ _ rfl (ih y p ▸ q) (h n)
  have := inj (only _ _ ((k _).mp (e _))); omega

/-- What always goes up never comes back. -/
theorem rising {α : Type*} [Preorder α] {f : S → S} (P : S → Prop) (r : S → α) {a : S} (ha : P a)
    (step : ∀ x, P x → P (f x) ∧ r x < r (f x)) : ¬ Unary.EventuallyPeriodic f := by
  have p : ∀ n, P (Unary.power f a n) := fun n => by
    induction n with
    | zero => exact ha
    | succ n ih => exact (step _ ih).1
  have m : StrictMono fun n => r (Unary.power f a n) := strictMono_nat_of_lt_succ fun n => (step _ (p n)).2
  exact total (Unary.power f a) (fun _ => rfl) fun _ _ h => m.injective (congrArg r h)
/-- From a, one always goes on, and stays in P. -/
theorem orbit {f : S → S → Prop} (P : S → Prop) {a : S} (ha : P a) (step : ∀ x, P x → ∃ y, f x y ∧ P y) :
    ∃ x : ℕ → S, x 0 = a ∧ ∀ n, P (x n) ∧ f (x n) (x (n + 1)) := by
  choose g hg using step
  let x : ℕ → {x // P x} := fun n => n.rec ⟨a, ha⟩ fun _ x => ⟨g x.1 x.2, (hg x.1 x.2).2⟩
  exact ⟨fun n => (x n).1, rfl, fun n => ⟨(x n).2, (hg (x n).1 (x n).2).1⟩⟩
theorem partial_rising {α : Type*} [Preorder α] {f : S → S → Prop} (w : PartialUnary.WellDefined f) (P : S → Prop) (r : S → α)
    {a : S} (ha : P a) (step : ∀ x, P x → ∃ y, f x y ∧ P y ∧ r x < r y) : ¬ PartialUnary.EventuallyPeriodic f := by
  obtain ⟨x, _, h⟩ := orbit (f := fun x y => f x y ∧ r x < r y) P ha fun x hx => by
    obtain ⟨y, p, q, r⟩ := step x hx; exact ⟨y, ⟨p, r⟩, q⟩
  have m : StrictMono fun n => r (x n) := strictMono_nat_of_lt_succ fun n => (h n).2.2
  exact «partial» w x (fun n => (h n).2.1) fun _ _ h => m.injective (congrArg r h)

/-- One can only come back to where one went from, which nothing gives. -/
theorem never_back {f : S → S → Prop} (x : ℕ → S) (h : ∀ n, f (x n) (x (n + 1))) (inj : ∀ n m y, f (x n) y → f (x m) y → x n = x m)
    (no : ∀ n, ¬ f (x n) (x 0)) : Function.Injective x := by
  have key : ∀ m k, x m ≠ x (m + (k + 1)) := fun m k => by
    induction m with
    | zero => exact fun e => no k (by have := h k; rwa [← (show 0 + (k + 1) = k + 1 by omega), ← e] at this)
    | succ m ih =>
      intro e
      refine ih (inj _ _ _ (h m) ?_)
      have := h (m + (k + 1)); rwa [show m + (k + 1) + 1 = m + 1 + (k + 1) by omega, ← e] at this
  intro m n e
  rcases lt_trichotomy m n with l | l | l
  · exact absurd (show x m = x (m + (n - m - 1 + 1)) by rw [e]; congr 1; omega) (key _ _)
  · exact l
  · exact absurd (show x n = x (n + (m - n - 1 + 1)) by rw [← e]; congr 1; omega) (key _ _)
theorem partial_outside {f : S → S → Prop} (w : PartialUnary.WellDefined f) (P : S → Prop) {a : S} (ha : P a)
    (step : ∀ x, P x → ∃ y, f x y ∧ P y) (inj : ∀ x y v, P x → P y → f x v → f y v → x = y) (no : ∀ x, P x → ¬ f x a) :
    ¬ PartialUnary.EventuallyPeriodic f := by
  obtain ⟨x, e, h⟩ := orbit P ha step
  exact «partial» w x (fun n => (h n).2) (never_back x (fun n => (h n).2) (fun n m y => inj _ _ _ (h n).1 (h m).1)
    fun n => e ▸ no _ (h n).1)
theorem outside {f : S → S} (P : S → Prop) {a : S} (ha : P a) (step : ∀ x, P x → P (f x))
    (inj : ∀ x y, P x → P y → f x = f y → x = y) (no : ∀ x, P x → f x ≠ a) : ¬ Unary.EventuallyPeriodic f := by
  obtain ⟨x, e, h⟩ := orbit (f := fun x y => f x = y) P ha fun x hx => ⟨_, rfl, step x hx⟩
  exact total x (fun n => (h n).2) (never_back (f := fun x y => f x = y) x (fun n => (h n).2)
    (fun n m y p q => inj _ _ (h n).1 (h m).1 (p.trans q.symm)) fun n => e ▸ no _ (h n).1)

/-- On a part of the set, `f` does what `g` does. -/
theorem part {T : Type*} {f : S → S} {g : T → T} (i : T → S) (inj : Function.Injective i) (same : ∀ x, f (i x) = i (g x))
    (h : ¬ Unary.EventuallyPeriodic g) : ¬ Unary.EventuallyPeriodic f := mt (fun k a => by
  obtain ⟨m, n, k⟩ := k (i a)
  have e : ∀ n, Unary.power f (i a) n = i (Unary.power g a n) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg f ih).trans (same _)
  rw [e, e] at k; exact ⟨m, n, inj k⟩) h

/-! ### Always an end -/

section
variable {f : S → S → Prop}

/-- Going on from a is to go to f(a), and then on. -/
theorem power_succ {a x : S} (w : PartialUnary.WellDefined f) (h : f a x) (n : ℕ) :
    ∀ v, PartialUnary.Power f a (n + 1) v ↔ PartialUnary.Power f x n v := by
  induction n with
  | zero => exact fun v => ⟨fun ⟨y, e, k⟩ => w _ _ _ _ rfl (show f a v from e ▸ k) h, fun e => ⟨a, rfl, e ▸ h⟩⟩
  | succ n ih => exact fun v => exists_congr fun y => and_congr_left fun _ => ih y
/-- It does not change any more, or there is nothing any more. -/
abbrev Ends (f : S → S → Prop) (a : S) : Prop := ∃ m, ∀ v, PartialUnary.Power f a (m + 1) v ↔ PartialUnary.Power f a m v
theorem ends_none {a : S} (h : ∀ x, ¬ f a x) : Ends f a := by
  have none : ∀ n v, ¬ PartialUnary.Power f a (n + 1) v := fun n => by
    induction n with
    | zero => rintro v ⟨y, rfl, k⟩; exact h v k
    | succ n ih => rintro v ⟨y, k, _⟩; exact ih y k
  exact ⟨1, fun v => iff_of_false (none 1 v) (none 0 v)⟩
theorem ends_same {a : S} (w : PartialUnary.WellDefined f) (h : f a a) : Ends f a :=
  ⟨0, fun v => ⟨fun ⟨y, e, k⟩ => w _ _ _ _ rfl (show f a v from e ▸ k) h, fun e => ⟨a, rfl, e.symm ▸ h⟩⟩⟩
theorem ends_next {a x : S} (w : PartialUnary.WellDefined f) (h : f a x) : Ends f x → Ends f a := fun ⟨m, k⟩ =>
  ⟨m + 1, fun v => by rw [power_succ w h, power_succ w h]; exact k v⟩
theorem ends_from {a : S} (w : PartialUnary.WellDefined f) (h : ∀ x, f a x → Ends f x) : Ends f a := by
  by_cases e : ∃ x, f a x
  · obtain ⟨x, hx⟩ := e; exact ends_next w hx (h x hx)
  · exact ends_none fun x hx => e ⟨x, hx⟩

/-- Each step goes down in the whole numbers, or nowhere. -/
theorem falls (w : PartialUnary.WellDefined f) (P : S → Prop) (r : S → ℕ) (h : ∀ a x, P a → f a x → x = a ∨ P x ∧ r x < r a) :
    ∀ a, P a → Ends f a := by
  suffices ∀ n a, r a = n → P a → Ends f a from fun a => this _ a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro a rfl ha
    by_cases e : f a a
    · exact ends_same w e
    · refine ends_from w fun x hx => ?_
      rcases h a x ha hx with rfl | ⟨p, l⟩
      · exact absurd hx e
      · exact ih _ l x rfl p
/-- Each step goes down by at least d, and f is not defined below 0. -/
theorem drops (w : PartialUnary.WellDefined f) (P : S → Prop) (r : S → ℝ) {d : ℝ} (d0 : 0 < d)
    (h : ∀ a x, P a → f a x → P x ∧ 0 < r a ∧ r x ≤ r a - d) : ∀ a, P a → Ends f a := by
  refine falls w P (fun a => ⌈r a / d⌉₊) fun a x ha hx => .inr ?_
  obtain ⟨p, q, l⟩ := h a x ha hx
  refine ⟨p, Nat.lt_ceil.mpr ?_⟩
  have k : r x / d ≤ r a / d - 1 := by rw [div_sub_one d0.ne']; exact div_le_div_of_nonneg_right l d0.le
  have pos : 0 < r a / d := div_pos q d0
  rcases le_or_gt (r x / d) 0 with n | n
  · rw [Nat.ceil_eq_zero.mpr n]; exact_mod_cast pos
  · linarith [Nat.ceil_lt_add_one n.le]
theorem periodic (h : ∀ a, Ends f a) : PartialUnary.EventuallyPeriodic f := fun a => (h a).elim fun m k => ⟨m, 0, k⟩
theorem total_falls {f : ℕ → ℕ} (h : ∀ a, f a ≤ a) : Unary.EventuallyPeriodic f := fun a => by
  obtain ⟨m, k⟩ := falls (f := PartialUnary.graph f) (fun _ _ _ _ e p q => by subst e; exact p.symm.trans q) (fun _ => True) id
    (fun a x _ e => by rcases (h a).eq_or_lt with l | l; exacts [.inl (e.symm.trans l), .inr ⟨trivial, show x < a from e ▸ l⟩]) a trivial
  exact ⟨m, 0, by simpa using k⟩

/-- All steps back bring nearer to d. One that could go on for ever would already be d. -/
theorem leaves {f : ℝ → ℝ → Prop} (w : PartialUnary.WellDefined f) (D : ℝ → Prop) {d q B : ℝ} (hd : f d d) (q0 : 0 ≤ q) (q1 : q < 1)
    (B0 : ∀ x, D x → |x - d| ≤ B) (near : ∀ a x, f a x → D a → D x → |a - d| ≤ q * |x - d|)
    {a : ℝ} (ha : D a) (stay : ∀ a x y, D a → f a x → f x y → D x) : Ends f a := by
  by_cases e : ∃ n, ∀ v, ¬ PartialUnary.Power f a n v
  · obtain ⟨n, h⟩ := e
    exact ⟨n, fun v => iff_of_false (fun ⟨y, k, _⟩ => h y k) (h v)⟩
  · simp only [not_exists, not_forall, not_not] at e
    -- with n steps back from there
    have back : ∀ n x y, PartialUnary.Power f a n x → f x y → D x ∧ |a - d| ≤ q ^ n * |x - d| := fun n => by
      induction n with
      | zero => rintro x y rfl _; exact ⟨ha, by rw [pow_zero, one_mul]⟩
      | succ n ih =>
        rintro x y ⟨z, h, k⟩ l
        obtain ⟨p, r⟩ := ih z x h k
        have s := stay z x y p k l
        refine ⟨s, r.trans ?_⟩
        rw [pow_succ, mul_assoc]; exact mul_le_mul_of_nonneg_left (near z x k p s) (pow_nonneg q0 n)
    have all (n : ℕ) : |a - d| ≤ q ^ n * B := by
      obtain ⟨y, x, h, k⟩ := e (n + 1)
      obtain ⟨p, r⟩ := back n x y h k
      exact r.trans (mul_le_mul_of_nonneg_left (B0 x p) (pow_nonneg q0 n))
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).mul_const B
    rw [zero_mul] at lim
    have z : |a - d| ≤ 0 := ge_of_tendsto' lim all
    have : a = d := sub_eq_zero.mp (abs_nonpos_iff.mp z)
    exact ends_same w (this ▸ hd)
end

end Odbas.Orbits
