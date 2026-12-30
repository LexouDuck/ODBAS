import Mathlib.Order.BoundedOrder.Lattice
import Mathlib.Data.Fintype.Pigeonhole
import Odbas.Binary
import Odbas.Endorelation
import Odbas.Pair

/-! Proofs for the lattices that have a least and a greatest element, such as the divisors of a
number. The meet and the join are the same thing seen from both ends, so they are proved together:
`Bounded f e z` says that `f` is the operation of a semilattice, where `e` changes nothing and `z`
takes all. For the meet, `e` is the greatest element and `z` the least. -/

namespace Odbas.Bounded
set_option linter.unusedSectionVars false
open Binary

structure Bounded {L : Type*} (f : L → L → L) (e z : L) : Prop where
  associative : Associative f
  commutative : Commutative f
  idempotent : Idempotent f
  neutral : Neutral f e
  takes : ∀ a, f z a = z

theorem meet {L : Type*} [Lattice L] [BoundedOrder L] : Bounded ((· ⊓ ·) : L → L → L) ⊤ ⊥ :=
  ⟨inf_assoc, inf_comm, inf_idem, fun a => ⟨inf_top_eq a, top_inf_eq a⟩, bot_inf_eq⟩
theorem join {L : Type*} [Lattice L] [BoundedOrder L] : Bounded ((· ⊔ ·) : L → L → L) ⊥ ⊤ :=
  ⟨sup_assoc, sup_comm, sup_idem, fun a => ⟨sup_bot_eq a, bot_sup_eq a⟩, top_sup_eq⟩

variable {L : Type*} {f : L → L → L} {e z : L} (b : Bounded f e z)
include b

theorem closed : Closed f := fun _ _ => ⟨_, rfl⟩
theorem wellDefined : WellDefined f := by rintro a b c d rfl rfl; rfl
theorem associative : Associative f := b.associative
theorem commutative : Commutative f := b.commutative
theorem idempotent : Idempotent f := b.idempotent
theorem only {g : L} (h : Neutral f g) : g = e := (b.neutral g).2.symm.trans (h e).1
theorem unital : Unital f := ⟨e, b.neutral, fun _ => only b⟩
theorem taken (a : L) : f a z = z := (b.commutative a z).trans (b.takes a)
theorem absorbant : Absorbant f := ⟨z, fun a => ⟨taken b a, b.takes a⟩⟩
theorem medial : Medial f := fun a c d g => by
  rw [b.associative, b.associative, ← b.associative c, b.commutative c d, b.associative d]
theorem leftAutodistributive : LeftAutodistributive f := fun a c d => by
  have := medial b a a c d; rwa [b.idempotent] at this
theorem uniquelyRegular : UniquelyRegular f := fun a =>
  ⟨a, by simp only [b.idempotent, and_self], fun y ⟨h, k⟩ => by
    rw [b.commutative a y, b.associative, b.idempotent] at h
    rw [b.commutative y a, b.associative, b.idempotent, b.commutative a y] at k
    exact k.symm.trans h⟩

/-! What fails as soon as there are two elements. -/
section
variable (h : z ≠ e)
include h

theorem not_weaklyInversible : ¬ WeaklyInversible f := fun ⟨g, n, i⟩ => h <| by
  have g : g = e := n.elim (fun n => (b.neutral g).1.symm.trans (n e)) fun n => (b.neutral g).2.symm.trans (n e)
  subst g; obtain ⟨x, k, _⟩ := i z; exact (b.takes x).symm.trans k
theorem not_leftInversible : ¬ LeftInversible f := fun ⟨g, n, i⟩ => h <| by
  obtain rfl := only b n; obtain ⟨x, k⟩ := i z; exact (taken b x).symm.trans k
theorem not_rightInversible : ¬ RightInversible f := fun ⟨g, n, i⟩ => h <| by
  obtain rfl := only b n; obtain ⟨x, k⟩ := i z; exact (b.takes x).symm.trans k
theorem not_leftCancellative : ¬ LeftCancellative f := fun k =>
  h (k z z e ((b.takes z).trans (b.takes e).symm))
theorem not_rightCancellative : ¬ RightCancellative f := fun k =>
  h (k z z e ((b.takes z).trans (taken b e).symm))
theorem not_centerless : ¬ Centerless f := Binary.not_centerless b.neutral (b.commutative z) h
theorem not_anticommutative : ¬ Anticommutative f := fun ⟨g, n, k⟩ => h <| by
  obtain rfl := only b n; have := k z z; rwa [b.takes, b.takes] at this
theorem not_leftAnticommutative : ¬ LeftAnticommutative f := fun ⟨g, n, k⟩ => h <| by
  obtain rfl := only b n; obtain ⟨c, ⟨i, _⟩, _⟩ := k z; exact (b.takes c).symm.trans i
theorem not_rightAnticommutative : ¬ RightAnticommutative f := fun ⟨g, n, k⟩ => h <| by
  obtain rfl := only b n; obtain ⟨c, ⟨i, _⟩, _⟩ := k z; exact (b.takes c).symm.trans i
theorem not_unipotent : ¬ Unipotent f := fun k =>
  h ((b.idempotent z).symm.trans ((k z e).trans (b.idempotent e)))
theorem not_periodic : ¬ Periodic f := fun ⟨g, n, k⟩ => h <| by
  obtain rfl := only b n
  obtain ⟨n, i⟩ := k z
  have : ∀ n, power f z n = z := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg (f · z) ih).trans (b.takes z)
  exact (this n).symm.trans i
theorem not_leftZeropotent : ¬ LeftZeropotent f := fun k => h <| by
  have := k e z; rwa [b.idempotent, b.takes] at this
theorem not_rightZeropotent : ¬ RightZeropotent f := fun k => h <| by
  have := k e z; rwa [b.idempotent, taken b] at this
theorem not_leftUnar : ¬ LeftUnar f := fun k =>
  h ((b.neutral z).2.symm.trans ((k e z e).trans (b.idempotent e)))
theorem not_rightUnar : ¬ RightUnar f := fun k =>
  h ((b.neutral z).1.symm.trans ((k e z e).trans (b.idempotent e)))
theorem not_leftZero : ¬ LeftZero f := fun k => h ((taken b e).symm.trans (k e z))
theorem not_rightZero : ¬ RightZero f := fun k => h ((b.takes e).symm.trans (k z e))
theorem not_central : ¬ Central f := fun k => h <| by
  have := k z e e; rwa [b.takes, b.takes] at this
theorem not_leftDivisible : ¬ LeftDivisible f := fun k => h <| by
  obtain ⟨x, i, _⟩ := k z e; exact (taken b x).symm.trans i
theorem not_rightDivisible : ¬ RightDivisible f := fun k => h <| by
  obtain ⟨x, i, _⟩ := k z e; exact (b.takes x).symm.trans i
end

end Odbas.Bounded

/-! ### Both operations together -/

namespace Odbas.Bounded.Both
open Binary Pair
variable {L : Type*} [Lattice L] [BoundedOrder L]

theorem absorptive : Absorptive ((· ⊔ ·) : L → L → L) (· ⊓ ·) :=
  fun _ _ => ⟨sup_inf_self, inf_sup_self⟩
theorem annihilating : Annihilating ((· ⊔ ·) : L → L → L) (· ⊓ ·) :=
  ⟨⊥, fun a => ⟨⟨bot_sup_eq a, sup_bot_eq a⟩, bot_inf_eq a, inf_bot_eq a⟩⟩
theorem nonTrivial (h : (⊥ : L) ≠ ⊤) : NonTrivial ((· ⊔ ·) : L → L → L) (· ⊓ ·) :=
  ⟨⊥, ⊤, join.neutral, meet.neutral, h.symm⟩
theorem not_nonTrivial (h : (⊥ : L) = ⊤) : ¬ NonTrivial ((· ⊔ ·) : L → L → L) (· ⊓ ·) :=
  fun ⟨_, _, _, _, n⟩ => n ((eq_bot_of_bot_eq_top h _).trans (eq_bot_of_bot_eq_top h _).symm)
theorem not_anticommutative (h : (⊥ : L) ≠ ⊤) :
    ¬ Pair.Anticommutative ((· ⊔ ·) : L → L → L) (· ⊓ ·) := fun ⟨z, n, k⟩ => h <| by
  obtain rfl := only join n; simpa using (k ⊤ ⊤).symm
/-- Two elements that only have the least one below both. -/
theorem not_noZeroDivisors {a b : L} (d : a ⊓ b = ⊥) (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    ¬ NoZeroDivisors ((· ⊔ ·) : L → L → L) (· ⊓ ·) := fun ⟨z, n, k⟩ => by
  obtain rfl := only join n; exact (k a b d).elim ha hb
theorem not_nonZeroInversible {a : L} (h : a ≠ ⊥) (t : a ≠ ⊤) :
    ¬ NonZeroInversible ((· ⊔ ·) : L → L → L) (· ⊓ ·) := fun ⟨z, e, _, n, m, k⟩ => by
  obtain rfl := only join fun a => ⟨(n a).2, (n a).1⟩
  obtain rfl := only meet fun a => ⟨(m a).2, (m a).1⟩
  obtain ⟨b, i, _⟩ := k a h
  exact t (top_le_iff.mp (i ▸ inf_le_left))

end Odbas.Bounded.Both

/-! ### The order -/

namespace Odbas.Bounded.Order
set_option linter.unusedSectionVars false
open Endorelation
variable {L : Type*} [Lattice L] [BoundedOrder L]

theorem reflexive : Reflexive ((· ≤ ·) : L → L → Prop) := le_refl
theorem antiSymmetric : AntiSymmetric ((· ≤ ·) : L → L → Prop) := fun _ _ => le_antisymm
theorem transitive : Transitive ((· ≤ ·) : L → L → Prop) := fun _ _ _ => le_trans
theorem hasLeast : HasLeast ((· ≤ ·) : L → L → Prop) := ⟨⊥, fun _ => bot_le⟩
theorem hasGreatest : HasGreatest ((· ≤ ·) : L → L → Prop) := ⟨⊤, fun _ => le_top⟩
theorem hasIncreasingPair [Finite L] : HasIncreasingPair ((· ≤ ·) : L → L → Prop) := fun x => by
  obtain ⟨i, j, n, e⟩ := Finite.exists_ne_map_eq_of_infinite x
  rcases Nat.lt_or_gt_of_ne n with l | l
  · exact ⟨i, j, l, e.le⟩
  · exact ⟨j, i, l, e.ge⟩

section
variable (h : (⊥ : L) ≠ ⊤)
include h
theorem not_symmetric : ¬ Endorelation.Symmetric ((· ≤ ·) : L → L → Prop) := fun k =>
  h (bot_unique (k ⊥ ⊤ bot_le)).symm
theorem not_leftUnique : ¬ LeftUnique ((· ≤ ·) : L → L → Prop) := fun k => h (k ⊥ ⊤ ⊤ bot_le le_rfl)
theorem not_rightUnique : ¬ RightUnique ((· ≤ ·) : L → L → Prop) := fun k =>
  h (k ⊥ ⊥ ⊤ le_rfl bot_le)
theorem not_difunctional : ¬ Difunctional ((· ≤ ·) : L → L → Prop) := fun k =>
  h (bot_unique (k ⊤ ⊤ ⊥ ⊥ le_rfl bot_le le_rfl)).symm
theorem not_compatible : ¬ Compatible ((· ≤ ·) : L → L → Prop) := fun k => by
  classical
  have := k 1 (fun x => if x 0 = ⊥ then ⊤ else ⊥) (fun _ => ⊥) (fun _ => ⊤) fun _ => bot_le
  simp only [if_pos, if_neg h.symm] at this
  exact h (bot_unique this).symm
end

/-! Two elements of which neither is below the other. -/
section
variable {a b : L} (h : ¬ a ≤ b) (k : ¬ b ≤ a)
include h k
theorem not_comparable : ¬ Comparable ((· ≤ ·) : L → L → Prop) := fun c => (c a b).elim h k
theorem not_cotransitive : ¬ Cotransitive ((· ≤ ·) : L → L → Prop) := fun c =>
  (c a b a le_rfl).elim h k
theorem not_ferrers : ¬ Ferrers ((· ≤ ·) : L → L → Prop) := fun c =>
  (c a a b b le_rfl le_rfl).elim h k
theorem not_semitransitive : ¬ Semitransitive ((· ≤ ·) : L → L → Prop) := fun c =>
  (c a a a b le_rfl le_rfl).elim h k
/-- c is above a, but not comparable with b either. -/
theorem not_transitivityOfIncomparability {c : L} (l : a ≤ c) (m : ¬ b ≤ c) (n : ¬ c ≤ b) :
    ¬ TransitivityOfIncomparability ((· ≤ ·) : L → L → Prop) := fun t =>
  (t a b c ⟨h, k⟩ ⟨m, n⟩).1 l
end

end Odbas.Bounded.Order
