import Odbas.Binary

/-! Properties of an operation that is not defined everywhere, such as ÷: it has no result for
some a and b.

Lean's own `a / 0` is 0 and `2 - 3` is 0 on ℕ, so proofs about these would be about other
operations. Here, the operation is given by its results: `op a b c` says that `a ○ b` is defined,
and is `c`. For ÷ on ℚ, it says that `b ≠ 0` and `a / b = c`.

- Two sides of an equation are equal when both are defined and are the same, or when neither is
  defined. So − is not commutative on ℕ: 3 − 2 is 1, but 2 − 3 is nothing.
- An element that is said to exist, such as a neutral one, has to be defined with all the others.

The names are those of the definitions for the `binary` kind. For an operation that is defined
everywhere, they say the same: that is proved at the end of this file. -/

namespace Odbas.Partial
variable {S : Type u} (op : S → S → S → Prop)

abbrev Closed : Prop := ∀ a b, ∃ c, op a b c
abbrev Neutral (e : S) : Prop := ∀ a, op a e a ∧ op e a a
abbrev Unital : Prop := Unique fun e => ∀ a, op a e a ∧ op e a a
abbrev LeftUnital : Prop := Unique fun e => ∀ a, op e a a
abbrev RightUnital : Prop := Unique fun e => ∀ a, op a e a
abbrev Inversible : Prop := ∃ e, Neutral op e ∧ ∀ a, ∃ b, op a b e ∧ op b a e
abbrev LeftInversible : Prop := ∃ e, Neutral op e ∧ ∀ a, ∃ b, op b a e
abbrev RightInversible : Prop := ∃ e, Neutral op e ∧ ∀ a, ∃ b, op a b e
abbrev WeaklyInversible : Prop :=
  ∃ e, ((∀ a, op e a a) ∨ (∀ a, op a e a)) ∧ ∀ a, ∃ b, op a b e ∧ op b a e
abbrev Regular : Prop := ∀ a, ∃ x y, op a x y ∧ op y a a
abbrev UniquelyRegular : Prop :=
  ∀ a, Unique fun x => (∃ y, op a x y ∧ op y a a) ∧ ∃ y, op x a y ∧ op y x x
abbrev InverseProperty : Prop := ∃ e, Neutral op e ∧ ∀ a, ∃ c, (op a c e ∧ op c a e) ∧
  ∀ b, (∃ x, op a b x ∧ op c x b) ∧ ∃ x, op b a x ∧ op x c b
abbrev LeftCancellative : Prop := ∀ a b c x, op a b x → op a c x → b = c
abbrev RightCancellative : Prop := ∀ a b c x, op b a x → op c a x → b = c
abbrev Cancellative : Prop := LeftCancellative op ∧ RightCancellative op
abbrev Associative : Prop :=
  ∀ a b c v, (∃ x, op a b x ∧ op x c v) ↔ ∃ x, op b c x ∧ op a x v
abbrev Flexible : Prop := ∀ a b v, (∃ x, op a b x ∧ op x a v) ↔ ∃ x, op b a x ∧ op a x v
abbrev Commutative : Prop := ∀ a b v, op a b v ↔ op b a v
abbrev LeftInvolutory : Prop := ∀ a b, ∃ x, op a b x ∧ op a x b
abbrev Semisymmetric : Prop := ∀ a b, ∃ x, op a b x ∧ op x a b
abbrev Centerless : Prop := ∃ e, Neutral op e ∧ ∀ z, (∀ a v, op z a v ↔ op a z v) → z = e
abbrev Anticommutative : Prop :=
  ∃ e, Neutral op e ∧ ∀ a b, ∃ x y, op a b x ∧ op b a y ∧ op x y e
abbrev LeftAnticommutative : Prop := ∃ e, Neutral op e ∧
  ∀ b, ∃ c, (op b c e ∧ op c b e) ∧ ∀ a v, op a b v ↔ op c a v
abbrev RightAnticommutative : Prop := ∃ e, Neutral op e ∧
  ∀ a, ∃ c, (op a c e ∧ op c a e) ∧ ∀ b v, op a b v ↔ op b c v
abbrev Absorbant : Prop := ∃ z, ∀ a, op a z z ∧ op z a z
abbrev LeftAbsorbant : Prop := ∃ z, ∀ a, op z a z
abbrev RightAbsorbant : Prop := ∃ z, ∀ a, op a z z
abbrev Idempotent : Prop := ∀ a, op a a a
abbrev Conservative : Prop := ∀ a b, op a b a ∨ op a b b
abbrev LeftRegular : Prop := ∀ a b v, (∃ x, op a b x ∧ op x a v) ↔ op a b v
abbrev Unipotent : Prop := ∀ a b v, op a a v ↔ op b b v
/-- `Power op a n x` says that `aⁿ⁺¹` is defined, and is `x`. -/
def Power (op : S → S → S → Prop) (a : S) : Nat → S → Prop
  | 0, x => x = a
  | n + 1, x => ∃ y, Power op a n y ∧ op y a x
abbrev Periodic : Prop := ∃ e, Neutral op e ∧ ∀ a, ∃ n, Power op a n e
abbrev TorsionFree : Prop := ∃ e, Neutral op e ∧ ∀ a n, Power op a n e → a = e
abbrev Radicable : Prop := ∀ a n, ∃ x, Power op x n a
/-- What can be made from `a` and `b`. -/
inductive Generated (op : S → S → S → Prop) (a b : S) : S → Prop
  | left : Generated op a b a
  | right : Generated op a b b
  | both {x y z : S} : Generated op a b x → Generated op a b y → op x y z → Generated op a b z
abbrev Diassociative : Prop := ∀ a b x y z, Generated op a b x → Generated op a b y → Generated op a b z →
  ∀ v, (∃ m, op x y m ∧ op m z v) ↔ ∃ m, op y z m ∧ op x m v
abbrev PowerAssociative : Prop := ∀ a m n v,
  (∃ x y, Power op a m x ∧ Power op a n y ∧ op x y v) ↔ Power op a (m + n + 1) v
abbrev LeftZeropotent : Prop := ∀ a b v, (∃ x, op a a x ∧ op b x v) ↔ op a a v
abbrev RightZeropotent : Prop := ∀ a b v, (∃ x, op a a x ∧ op x b v) ↔ op a a v
abbrev Zeropotent : Prop := LeftZeropotent op ∧ RightZeropotent op
/-- There is never more than one result. -/
abbrev WellDefined : Prop := ∀ a b c d x y, a = c → b = d → op a b x → op c d y → x = y
abbrev LeftUnar : Prop := ∀ a b c v, op a b v ↔ op a c v
abbrev RightUnar : Prop := ∀ a b c v, op b a v ↔ op c a v
abbrev Unar : Prop := LeftUnar op ∧ RightUnar op
abbrev LeftZero : Prop := ∀ a b, op a b a
abbrev RightZero : Prop := ∀ a b, op a b b
abbrev LeftAutodistributive : Prop := ∀ a b c v,
  (∃ x, op b c x ∧ op a x v) ↔ ∃ x y, op a b x ∧ op a c y ∧ op x y v
abbrev RightAutodistributive : Prop := ∀ a b c v,
  (∃ x, op b c x ∧ op x a v) ↔ ∃ x y, op b a x ∧ op c a y ∧ op x y v
abbrev Autodistributive : Prop := LeftAutodistributive op ∧ RightAutodistributive op
abbrev LeftAlternative : Prop :=
  ∀ a b v, (∃ x, op a a x ∧ op x b v) ↔ ∃ x, op a b x ∧ op a x v
abbrev RightAlternative : Prop :=
  ∀ a b v, (∃ x, op b a x ∧ op x a v) ↔ ∃ x, op a a x ∧ op b x v
abbrev Alternative : Prop := LeftAlternative op ∧ RightAlternative op
abbrev Moufang : Prop := ∀ a b c v,
  (∃ x y, op a c x ∧ op b x y ∧ op a y v) ↔ ∃ x y, op a b x ∧ op x a y ∧ op y c v
abbrev LeftSemimedial : Prop := ∀ a b c v,
  (∃ x y, op a a x ∧ op b c y ∧ op x y v) ↔ ∃ x y, op a b x ∧ op a c y ∧ op x y v
abbrev RightSemimedial : Prop := ∀ a b c v,
  (∃ x y, op b c x ∧ op a a y ∧ op x y v) ↔ ∃ x y, op b a x ∧ op c a y ∧ op x y v
abbrev Semimedial : Prop := LeftSemimedial op ∧ RightSemimedial op
abbrev Medial : Prop := ∀ a b c d v,
  (∃ x y, op a b x ∧ op c d y ∧ op x y v) ↔ ∃ x y, op a c x ∧ op b d y ∧ op x y v
abbrev JordanIdentity : Prop := ∀ a b v,
  (∃ x y, op a b x ∧ op a a y ∧ op x y v) ↔ ∃ x y, op a a x ∧ op b x y ∧ op a y v
abbrev Central : Prop := ∀ a b c, ∃ x y, op a b x ∧ op b c y ∧ op x y b
/-- The functions of `n` variables that are made of the operation alone. Some are not defined everywhere. -/
inductive Built (op : S → S → S → Prop) {n : Nat} : ((Fin n → S) → S → Prop) → Prop
  | variable (i : Fin n) : Built op fun x v => v = x i
  | both {f g : (Fin n → S) → S → Prop} : Built op f → Built op g →
      Built op fun x v => ∃ p q, f x p ∧ g x q ∧ op p q v
abbrev FunctionallyComplete : Prop := ∀ n (f : (Fin (n + 1) → S) → S), Built op fun x v => v = f x
abbrev Rigid : Prop := ∀ f g : S → S, (∀ a, g (f a) = a) → (∀ a, f (g a) = a) →
  (∀ a b v, op a b v ↔ op (f a) (f b) (f v)) → ∀ a, f a = a
abbrev LeftDivisible : Prop := ∀ a b, Unique fun x => op x a b
abbrev RightDivisible : Prop := ∀ a b, Unique fun y => op a y b
abbrev Divisible : Prop := LeftDivisible op ∧ RightDivisible op
/-- It is defined everywhere, and it is a nilpotent group. -/
abbrev Nilpotent : Prop := ∃ f : S → S → S, (∀ a b c, op a b c ↔ f a b = c) ∧ Binary.Nilpotent f
/-- It is defined everywhere, and it is a solvable group. -/
abbrev Solvable : Prop := ∃ f : S → S → S, (∀ a b c, op a b c ↔ f a b = c) ∧ Binary.Solvable f
/-- It is defined everywhere, and it is a simple group. -/
abbrev Simple : Prop := ∃ f : S → S → S, (∀ a b c, op a b c ↔ f a b = c) ∧ Binary.Simple f

/-! ### When there is no neutral element -/

section
variable {op} (no : ∀ e, ¬ Neutral op e)
include no

theorem unital_of_no_neutral : ¬ Unital op := fun ⟨e, h, _⟩ => no e h
theorem centerless_of_no_neutral : ¬ Centerless op := fun ⟨e, h, _⟩ => no e h
theorem inversible_of_no_neutral : ¬ Inversible op := fun ⟨e, h, _⟩ => no e h
theorem leftInversible_of_no_neutral : ¬ LeftInversible op := fun ⟨e, h, _⟩ => no e h
theorem rightInversible_of_no_neutral : ¬ RightInversible op := fun ⟨e, h, _⟩ => no e h
theorem anticommutative_of_no_neutral : ¬ Anticommutative op := fun ⟨e, h, _⟩ => no e h
theorem leftAnticommutative_of_no_neutral : ¬ LeftAnticommutative op := fun ⟨e, h, _⟩ => no e h
theorem rightAnticommutative_of_no_neutral : ¬ RightAnticommutative op :=
  fun ⟨e, h, _⟩ => no e h
theorem periodic_of_no_neutral : ¬ Periodic op := fun ⟨e, h, _⟩ => no e h

end

/-! ### When it is not defined everywhere -/

section
variable {op} (no : ¬ Closed op)
include no
theorem not_semisymmetric_of : ¬ Semisymmetric op := fun h => no fun a b => (h a b).imp fun _ => And.left
theorem not_inverseProperty_of : ¬ InverseProperty op := fun ⟨_, _, h⟩ => no fun a b => by
  obtain ⟨_, _, h⟩ := h a; obtain ⟨⟨x, k, _⟩, _⟩ := h b; exact ⟨x, k⟩
theorem not_nilpotent_of : ¬ Nilpotent op := fun ⟨f, h, _⟩ => no fun a b => ⟨f a b, (h _ _ _).mpr rfl⟩
theorem not_solvable_of : ¬ Solvable op := fun ⟨f, h, _⟩ => no fun a b => ⟨f a b, (h _ _ _).mpr rfl⟩
theorem not_simple_of : ¬ Simple op := fun ⟨f, h, _⟩ => no fun a b => ⟨f a b, (h _ _ _).mpr rfl⟩
end

/-! ### When nothing can be put on the right of some `z`, as with ÷, whose `z` is 0 -/

section
variable {op} {z : S} (no : ∀ a c, ¬ op a z c)
include no

theorem no_neutral (e : S) : ¬ Neutral op e := fun h => no _ _ (h z).2
theorem not_closed : ¬ Closed op := fun h => by
  obtain ⟨c, hc⟩ := h z z; exact no _ _ hc
theorem not_leftUnital : ¬ LeftUnital op := fun ⟨_, h, _⟩ => no _ _ (h z)
theorem not_weaklyInversible : ¬ WeaklyInversible op := fun ⟨_, _, h⟩ => by
  obtain ⟨_, _, g⟩ := h z; exact no _ _ g
theorem not_regular : ¬ Regular op := fun h => by
  obtain ⟨_, _, _, g⟩ := h z; exact no _ _ g
theorem not_uniquelyRegular : ¬ UniquelyRegular op := fun h => by
  obtain ⟨_, ⟨⟨_, _, g⟩, _⟩, _⟩ := h z; exact no _ _ g
theorem not_absorbant : ¬ Absorbant op := fun ⟨_, h⟩ => no _ _ (h z).2
theorem not_leftAbsorbant : ¬ LeftAbsorbant op := fun ⟨_, h⟩ => no _ _ (h z)
theorem not_idempotent : ¬ Idempotent op := fun h => no _ _ (h z)
theorem not_conservative : ¬ Conservative op := fun h => (h z z).elim (no _ _) (no _ _)
theorem not_leftZero : ¬ LeftZero op := fun h => no _ _ (h z z)
theorem not_rightZero : ¬ RightZero op := fun h => no _ _ (h z z)
theorem not_central : ¬ Central op := fun h => by
  obtain ⟨_, _, _, g, _⟩ := h z z z; exact no _ _ g
theorem not_leftDivisible : ¬ LeftDivisible op := fun h => by
  obtain ⟨_, g, _⟩ := h z z; exact no _ _ g
theorem not_commutative {b v : S} (o : op z b v) : ¬ Commutative op :=
  fun h => no _ _ ((h z b v).mp o)
theorem not_unipotent {a v : S} (o : op a a v) : ¬ Unipotent op :=
  fun h => no _ _ ((h a z v).mp o)
theorem not_leftUnar {a b v : S} (o : op a b v) : ¬ LeftUnar op :=
  fun h => no _ _ ((h a b z v).mp o)
theorem not_rightZeropotent {a v : S} (o : op a a v) : ¬ RightZeropotent op := fun h => by
  obtain ⟨_, _, g⟩ := (h a z v).mpr o; exact no _ _ g

end

/-! ### Operations that are defined everywhere -/

section
set_option linter.unusedSimpArgs false
variable (f : S → S → S)

/-- An operation as its results. -/
abbrev graph (a b c : S) : Prop := f a b = c

@[simp] theorem same_results (a b : S) : (∀ v, a = v ↔ b = v) ↔ a = b :=
  ⟨fun h => (h b).mpr rfl, fun h _ => h ▸ Iff.rfl⟩
@[simp] theorem power_graph (a : S) (n : Nat) (x : S) :
    Power (graph f) a n x ↔ Binary.power f a n = x := by
  induction n generalizing x with
  | zero => exact eq_comm
  | succ n ih => simp only [Power, ih, graph]; simp

example : Closed (graph f) ↔ Binary.Closed f := by
  simp [Closed, Binary.Closed, Neutral, Binary.Neutral]
example : Unital (graph f) ↔ Binary.Unital f := by
  simp [Unital, Binary.Unital, Neutral, Binary.Neutral]
example : LeftUnital (graph f) ↔ Binary.LeftUnital f := by
  simp [LeftUnital, Binary.LeftUnital, Neutral, Binary.Neutral]
example : RightUnital (graph f) ↔ Binary.RightUnital f := by
  simp [RightUnital, Binary.RightUnital, Neutral, Binary.Neutral]
example : Inversible (graph f) ↔ Binary.Inversible f := by
  simp [Inversible, Binary.Inversible, Neutral, Binary.Neutral]
example : LeftInversible (graph f) ↔ Binary.LeftInversible f := by
  simp [LeftInversible, Binary.LeftInversible, Neutral, Binary.Neutral]
example : RightInversible (graph f) ↔ Binary.RightInversible f := by
  simp [RightInversible, Binary.RightInversible, Neutral, Binary.Neutral]
example : WeaklyInversible (graph f) ↔ Binary.WeaklyInversible f := by
  simp [WeaklyInversible, Binary.WeaklyInversible, Neutral, Binary.Neutral]
example : Regular (graph f) ↔ Binary.Regular f := by
  simp [Regular, Binary.Regular, Neutral, Binary.Neutral]
example : UniquelyRegular (graph f) ↔ Binary.UniquelyRegular f := by
  simp [UniquelyRegular, Binary.UniquelyRegular, Neutral, Binary.Neutral]
example : LeftCancellative (graph f) ↔ Binary.LeftCancellative f := 
  ⟨fun h a b c e => h a b c _ e rfl, fun h a b c _ e g => h a b c (e.trans g.symm)⟩
example : RightCancellative (graph f) ↔ Binary.RightCancellative f := 
  ⟨fun h a b c e => h a b c _ e rfl, fun h a b c _ e g => h a b c (e.trans g.symm)⟩
example : Associative (graph f) ↔ Binary.Associative f := by
  simp [Associative, Binary.Associative, Neutral, Binary.Neutral]
example : Flexible (graph f) ↔ Binary.Flexible f := by
  simp [Flexible, Binary.Flexible, Neutral, Binary.Neutral]
example : Commutative (graph f) ↔ Binary.Commutative f := by
  simp [Commutative, Binary.Commutative, Neutral, Binary.Neutral]
example : Centerless (graph f) ↔ Binary.Centerless f := by
  simp [Centerless, Binary.Centerless, Neutral, Binary.Neutral]
example : Anticommutative (graph f) ↔ Binary.Anticommutative f := by
  simp [Anticommutative, Binary.Anticommutative, Neutral, Binary.Neutral]
example : LeftAnticommutative (graph f) ↔ Binary.LeftAnticommutative f := by
  simp [LeftAnticommutative, Binary.LeftAnticommutative, Neutral, Binary.Neutral]
example : RightAnticommutative (graph f) ↔ Binary.RightAnticommutative f := by
  simp [RightAnticommutative, Binary.RightAnticommutative, Neutral, Binary.Neutral]
example : Absorbant (graph f) ↔ Binary.Absorbant f := by
  simp [Absorbant, Binary.Absorbant, Neutral, Binary.Neutral]
example : LeftAbsorbant (graph f) ↔ Binary.LeftAbsorbant f := by
  simp [LeftAbsorbant, Binary.LeftAbsorbant, Neutral, Binary.Neutral]
example : RightAbsorbant (graph f) ↔ Binary.RightAbsorbant f := by
  simp [RightAbsorbant, Binary.RightAbsorbant, Neutral, Binary.Neutral]
example : Idempotent (graph f) ↔ Binary.Idempotent f := by
  simp [Idempotent, Binary.Idempotent, Neutral, Binary.Neutral]
example : Conservative (graph f) ↔ Binary.Conservative f := by
  simp [Conservative, Binary.Conservative, Neutral, Binary.Neutral]
example : Unipotent (graph f) ↔ Binary.Unipotent f := by
  simp [Unipotent, Binary.Unipotent, Neutral, Binary.Neutral]
example : Periodic (graph f) ↔ Binary.Periodic f := by
  simp [Periodic, Binary.Periodic, Neutral, Binary.Neutral]
example : PowerAssociative (graph f) ↔ Binary.PowerAssociative f := by
  simp [PowerAssociative, Binary.PowerAssociative, Neutral, Binary.Neutral]
example : LeftZeropotent (graph f) ↔ Binary.LeftZeropotent f := by
  simp [LeftZeropotent, Binary.LeftZeropotent, Neutral, Binary.Neutral]
example : RightZeropotent (graph f) ↔ Binary.RightZeropotent f := by
  simp [RightZeropotent, Binary.RightZeropotent, Neutral, Binary.Neutral]
example : WellDefined (graph f) ↔ Binary.WellDefined f := 
  ⟨fun h a b c d e g => h a b c d _ _ e g rfl rfl,
    fun h a b c d _ _ e g l r => l.symm.trans ((h a b c d e g).trans r)⟩
example : LeftUnar (graph f) ↔ Binary.LeftUnar f := by
  simp [LeftUnar, Binary.LeftUnar, Neutral, Binary.Neutral]
example : RightUnar (graph f) ↔ Binary.RightUnar f := by
  simp [RightUnar, Binary.RightUnar, Neutral, Binary.Neutral]
example : LeftZero (graph f) ↔ Binary.LeftZero f := by
  simp [LeftZero, Binary.LeftZero, Neutral, Binary.Neutral]
example : RightZero (graph f) ↔ Binary.RightZero f := by
  simp [RightZero, Binary.RightZero, Neutral, Binary.Neutral]
example : LeftAutodistributive (graph f) ↔ Binary.LeftAutodistributive f := by
  simp [LeftAutodistributive, Binary.LeftAutodistributive, Neutral, Binary.Neutral]
example : RightAutodistributive (graph f) ↔ Binary.RightAutodistributive f := by
  simp [RightAutodistributive, Binary.RightAutodistributive, Neutral, Binary.Neutral]
example : LeftAlternative (graph f) ↔ Binary.LeftAlternative f := by
  simp [LeftAlternative, Binary.LeftAlternative, Neutral, Binary.Neutral]
example : RightAlternative (graph f) ↔ Binary.RightAlternative f := by
  simp [RightAlternative, Binary.RightAlternative, Neutral, Binary.Neutral]
example : Moufang (graph f) ↔ Binary.Moufang f := by
  simp [Moufang, Binary.Moufang, Neutral, Binary.Neutral]
example : LeftSemimedial (graph f) ↔ Binary.LeftSemimedial f := by
  simp [LeftSemimedial, Binary.LeftSemimedial, Neutral, Binary.Neutral]
example : RightSemimedial (graph f) ↔ Binary.RightSemimedial f := by
  simp [RightSemimedial, Binary.RightSemimedial, Neutral, Binary.Neutral]
example : Medial (graph f) ↔ Binary.Medial f := by
  simp [Medial, Binary.Medial, Neutral, Binary.Neutral]
example : JordanIdentity (graph f) ↔ Binary.JordanIdentity f := by
  simp [JordanIdentity, Binary.JordanIdentity, Neutral, Binary.Neutral]
example : Central (graph f) ↔ Binary.Central f := by
  simp [Central, Binary.Central, Neutral, Binary.Neutral]
example : LeftDivisible (graph f) ↔ Binary.LeftDivisible f := by
  simp [LeftDivisible, Binary.LeftDivisible, Neutral, Binary.Neutral]
example : RightDivisible (graph f) ↔ Binary.RightDivisible f := by
  simp [RightDivisible, Binary.RightDivisible, Neutral, Binary.Neutral]

end
end Odbas.Partial
