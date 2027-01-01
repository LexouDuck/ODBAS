import Odbas.Unary

/-! Properties of a function that is not defined everywhere, such as 1/x or the choice of some
columns of a table: `f a b` says that `f(a)` is defined, and is `b`. The conventions are those of
`Odbas/Partial.lean`. -/

namespace Odbas.PartialUnary
variable {S : Type u} (f : S → S → Prop)

abbrev Closed : Prop := ∀ a, ∃ x, f a x
abbrev HasFixedPoint : Prop := ∃ x, f x x
abbrev HasUniqueFixedPoint : Prop := Unique fun x => f x x
abbrev Identity : Prop := ∀ a, f a a
abbrev AntiIdentity : Prop := ∀ a, ¬ f a a
abbrev Constant : Prop := ∀ a b v, f a v ↔ f b v
abbrev Involutive : Prop := ∀ a, ∃ x, f a x ∧ f x a
abbrev Idempotent : Prop := ∀ a v, (∃ x, f a x ∧ f x v) ↔ f a v
/-- `Power f a n x` says that `fⁿ(a)` is defined, and is `x`. -/
def Power (f : S → S → Prop) (a : S) : Nat → S → Prop
  | 0, x => x = a
  | n + 1, x => ∃ y, Power f a n y ∧ f y x
abbrev Potent : Prop := ∀ a, ∃ n, ∀ v, Power f a (n + 2) v ↔ f a v
/-- Leaving the elements for which `f` is defined is an end to it, too. -/
abbrev EventuallyPeriodic : Prop := ∀ a, ∃ m n, ∀ v, Power f a (m + (n + 1)) v ↔ Power f a m v
abbrev Unipotent : Prop := ∀ a b v, (∃ x, f a x ∧ f x v) ↔ ∃ x, f b x ∧ f x v
/-- There is never more than one result. -/
abbrev WellDefined : Prop := ∀ a b x y, a = b → f a x → f b y → x = y
abbrev Injective : Prop := ∀ a b x, f a x → f b x → a = b
abbrev Surjective : Prop := ∀ a, ∃ x, f x a
abbrev Bijective : Prop := Injective f ∧ Surjective f

/-! The properties below are about the elements for which `f` is defined: √ is increasing, even
though −1 ≤ 4 and √−1 is not defined. -/

abbrev Increasing [LE S] : Prop := ∀ a b x y, f a x → f b y → a ≤ b → x ≤ y
abbrev Decreasing [LE S] : Prop := ∀ a b x y, f a x → f b y → a ≤ b → y ≤ x
abbrev StrictlyIncreasing [LT S] : Prop := ∀ a b x y, f a x → f b y → a < b → x < y
abbrev StrictlyDecreasing [LT S] : Prop := ∀ a b x y, f a x → f b y → a < b → y < x
abbrev Monotonic [LE S] : Prop := Increasing f ∨ Decreasing f
abbrev StrictlyMonotonic [LT S] : Prop := StrictlyIncreasing f ∨ StrictlyDecreasing f

/-- With `f(a)`, `f(−a)` must be defined. -/
abbrev Even [Neg S] : Prop := ∀ a x, f a x → f (-a) x
abbrev Odd [Neg S] : Prop := ∀ a x, f a x → f (-a) (-x)
abbrev Periodic [Zero S] [Add S] : Prop := ∃ p : S, p ≠ 0 ∧ ∀ a x, f a x ↔ f (a + p) x
/-- With `f(a)` and `f(b)`, `f(a + b)` must be defined. -/
abbrev Additive [Add S] : Prop := ∀ a b x y, f a x → f b y → f (a + b) (x + y)
abbrev Multiplicative [Mul S] : Prop := ∀ a b x y, f a x → f b y → f (a * b) (x * y)
abbrev Exponential [Add S] [Mul S] : Prop := ∀ a b x y, f a x → f b y → f (a + b) (x * y)
abbrev Logarithmic [Add S] [Mul S] : Prop := ∀ a b x y, f a x → f b y → f (a * b) (x + y)
abbrev Extensive [LE S] : Prop := ∀ a x, f a x → a ≤ x
abbrev ClosureOperator [LE S] : Prop := Extensive f ∧ Increasing f ∧ Idempotent f
abbrev Bounded [LE S] : Prop := ∃ m n, ∀ a x, f a x → m ≤ x ∧ x ≤ n
abbrev Superadditive [Add S] [LE S] : Prop :=
  ∀ a b x y, f a x → f b y → ∃ v, f (a + b) v ∧ x + y ≤ v
abbrev Concave [Zero S] [One S] [Add S] [Sub S] [Mul S] [LE S] : Prop :=
  ∀ a b t x y : S, f a x → f b y → 0 ≤ t ∧ t ≤ 1 →
    ∃ v, f (t * a + (1 - t) * b) v ∧ t * x + (1 - t) * y ≤ v
abbrev Subadditive [Add S] [LE S] : Prop :=
  ∀ a b x y, f a x → f b y → ∃ v, f (a + b) v ∧ v ≤ x + y
abbrev Convex [Zero S] [One S] [Add S] [Sub S] [Mul S] [LE S] : Prop :=
  ∀ a b t x y : S, f a x → f b y → 0 ≤ t ∧ t ≤ 1 →
    ∃ v, f (t * a + (1 - t) * b) v ∧ v ≤ t * x + (1 - t) * y

/-- `f(a)` is defined, and is `b`, for a function to `Option S`. -/
abbrev results (f : S → Option S) (a b : S) : Prop := f a = some b

/-! ### What follows from other properties, for functions to `Option S` -/

section
variable {f : S → Option S} {f' : S → S → Prop}

theorem wellDefined : WellDefined (results f) := by
  rintro a _ x y rfl h g; exact Option.some.inj (h.symm.trans g)
theorem antiIdentity_iff : AntiIdentity f' ↔ ¬ HasFixedPoint f' :=
  ⟨fun h ⟨x, k⟩ => h x k, fun h x k => h ⟨x, k⟩⟩
theorem potent_of_idempotent (h : Idempotent f') : Potent f' := fun a => ⟨0, fun v => by
  simpa [Power] using h a v⟩
theorem idempotent_iff :
    Idempotent (results f) ↔ ∀ a, (f a).bind f = f a := by
  constructor
  · exact fun h a => Option.ext fun v => by simpa [Option.bind_eq_some_iff] using h a v
  · intro h a v
    have := congrArg (· = some v) (h a); simpa [Option.bind_eq_some_iff] using this
theorem unipotent_iff :
    Unipotent (results f) ↔ ∀ a b, (f a).bind f = (f b).bind f := by
  constructor
  · exact fun h a b => Option.ext fun v => by simpa [Option.bind_eq_some_iff] using h a b v
  · intro h a b v
    have := congrArg (· = some v) (h a b); simpa [Option.bind_eq_some_iff] using this

end

/-! ### Functions that are defined everywhere -/

section
variable (f : S → S)

/-- A function as its results. -/
abbrev graph (a b : S) : Prop := f a = b

@[simp] theorem power_graph (a : S) (n : Nat) (x : S) :
    Power (graph f) a n x ↔ Unary.power f a n = x := by
  induction n generalizing x with
  | zero => exact eq_comm
  | succ n ih => simp only [Power, ih, graph]; simp
theorem same_results (a b : S) : (∀ v, a = v ↔ b = v) ↔ a = b :=
  ⟨fun h => (h b).mpr rfl, fun h _ => h ▸ Iff.rfl⟩

example : Closed (graph f) ↔ Unary.Closed f := Iff.rfl
example : HasFixedPoint (graph f) ↔ Unary.HasFixedPoint f := Iff.rfl
example : Identity (graph f) ↔ Unary.Identity f := Iff.rfl
example : AntiIdentity (graph f) ↔ Unary.AntiIdentity f := Iff.rfl
example : Constant (graph f) ↔ Unary.Constant f := by simp [Constant, same_results]
example : Involutive (graph f) ↔ Unary.Involutive f := by simp [Involutive]
example : Idempotent (graph f) ↔ Unary.Idempotent f := by simp [Idempotent, same_results]
example : Potent (graph f) ↔ Unary.Potent f := by simp only [Potent, power_graph, same_results]
example : Unipotent (graph f) ↔ Unary.Unipotent f := by simp [Unipotent, same_results]
example : WellDefined (graph f) ↔ Unary.WellDefined f :=
  ⟨fun h a b e => h a b _ _ e rfl rfl, fun h a b _ _ e x y => x ▸ y ▸ h a b e⟩
example : Injective (graph f) ↔ Unary.Injective f := by
  simp only [Injective, Unary.Injective, graph, ne_eq]
  exact ⟨fun h a b n e => n (h a b _ e rfl), fun h a b x p q => Classical.byContradiction
    fun n => h a b n (p.trans q.symm)⟩
example : Surjective (graph f) ↔ Unary.Surjective f := Iff.rfl
example [LE S] : Increasing (graph f) ↔ Unary.Increasing f := by simp [Increasing]
example [LE S] : Decreasing (graph f) ↔ Unary.Decreasing f := by simp [Decreasing]
example [LT S] : StrictlyIncreasing (graph f) ↔ Unary.StrictlyIncreasing f := by
  simp [StrictlyIncreasing]
example [LT S] : StrictlyDecreasing (graph f) ↔ Unary.StrictlyDecreasing f := by
  simp [StrictlyDecreasing]
example [Neg S] : Even (graph f) ↔ Unary.Even f := by simp [Even]
example [Neg S] : Odd (graph f) ↔ Unary.Odd f := by simp [Odd]
example [Zero S] [Add S] : Periodic (graph f) ↔ Unary.Periodic f := by
  simp only [Periodic, same_results]
  exact exists_congr fun p => and_congr_right fun _ => forall_congr' fun a => eq_comm
example [Add S] : Additive (graph f) ↔ Unary.Additive f := by simp [Additive]
example [Mul S] : Multiplicative (graph f) ↔ Unary.Multiplicative f := by simp [Multiplicative]
example [Add S] [LE S] : Subadditive (graph f) ↔ Unary.Subadditive f := by simp [Subadditive]
example [Zero S] [One S] [Add S] [Sub S] [Mul S] [LE S] :
    Convex (graph f) ↔ Unary.Convex f := by
  simp only [Convex, graph, exists_eq_left']
  exact ⟨fun h a b t k => h a b t _ _ rfl rfl k, fun h a b t _ _ e g k => e ▸ g ▸ h a b t k⟩

end

end Odbas.PartialUnary
