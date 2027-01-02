import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.SymmDiff
import Odbas.BoundedLattices
import Odbas.Operations
import Odbas.Part
import Odbas.Relations

/-! Proofs for everything that behaves like the subsets of some set: rows of bits, the finite sets of
numbers and their complements… or nearly so, like the open sets of ℝ. -/

/-! ### An operation where each element undoes itself, as ⊻ and ▵ do -/

namespace Odbas.Halves
open Binary
set_option linter.unusedSectionVars false

structure Halves {S : Type*} (f : S → S → S) (e : S) : Prop where
  associative : Associative f
  commutative : Commutative f
  neutral : Neutral f e
  self : ∀ a, f a a = e

variable {S : Type*} {f : S → S → S} {e : S} (h : Halves f e)
include h

theorem back (a b : S) : f a (f a b) = b := by rw [← h.associative, h.self, (h.neutral b).2]
theorem closed : Closed f := fun _ _ => ⟨_, rfl⟩
theorem wellDefined : WellDefined f := by rintro a b c d rfl rfl; rfl
theorem only {g : S} (n : Neutral f g) : g = e := (h.neutral g).2.symm.trans (n e).1
theorem unital : Unital f := ⟨e, h.neutral, fun _ => only h⟩
theorem inversible : Inversible f := ⟨e, h.neutral, fun a => ⟨a, h.self a, h.self a⟩⟩
theorem unipotent : Unipotent f := fun a b => (h.self a).trans (h.self b).symm
theorem periodic : Periodic f := ⟨e, h.neutral, fun a => ⟨1, h.self a⟩⟩
theorem medial : Medial f := fun a c d g => by
  rw [h.associative, h.associative, ← h.associative c, h.commutative c d, h.associative d]
theorem anticommutative : Anticommutative f := ⟨e, h.neutral, fun a b => by rw [h.commutative b a]; exact h.self _⟩
theorem leftAnticommutative : LeftAnticommutative f := ⟨e, h.neutral, fun b => ⟨b, ⟨h.self b, h.self b⟩, fun a => h.commutative a b⟩⟩
theorem rightAnticommutative : RightAnticommutative f := ⟨e, h.neutral, fun a => ⟨a, ⟨h.self a, h.self a⟩, fun b => h.commutative a b⟩⟩

section
variable {a : S} (n : a ≠ e)
include n
theorem not_idempotent : ¬ Idempotent f := fun k => n ((k a).symm.trans (h.self a))
theorem not_conservative : ¬ Conservative f := fun k => n (((k a a).elim id id).symm.trans (h.self a))
theorem not_torsionFree : ¬ TorsionFree f := fun ⟨g, m, k⟩ => n <| by
  obtain rfl := only h m; exact k a 1 (h.self a)
theorem not_centerless : ¬ Centerless f := fun ⟨g, m, k⟩ => n <| by
  obtain rfl := only h m; exact k a fun b => h.commutative a b
theorem not_radicable : ¬ Radicable f := fun k => n <| by
  obtain ⟨x, k⟩ := k a 1; exact k.symm.trans (h.self x)
/-- {e, a} is a group inside of it. -/
theorem not_simple {b : S} (m : b ≠ e) (o : b ≠ a) : ¬ Simple f := fun ⟨_, g, n', _, k⟩ => by
  obtain rfl := only h n'
  have eq {x y : S} (i : f x y = g) : x = y := by rw [← (h.neutral x).1, ← i, back h]
  have part : Normal f g fun x => x = g ∨ x = a := by
    refine ⟨.inl rfl, ?_, fun x y i l => eq i ▸ l, fun x y z i l => ?_⟩
    · rintro x y (rfl | rfl) (rfl | rfl)
      exacts [.inl (h.self _), .inr (h.neutral _).2, .inr (h.neutral _).1, .inl (h.self _)]
    · obtain rfl := eq i; rwa [h.commutative x z, h.associative, h.self, (h.neutral z).1]
  exact (k _ part).elim (fun k => n (k a (.inr rfl))) fun k => (k b).elim m o
end

theorem solvable : Solvable f := ⟨⟨⟨⟨closed h, h.associative⟩, unital h⟩, inversible h⟩, e, h.neutral, 1, fun a d => by
  generalize k : 1 = m at d
  induction d with
  | all => exact absurd k (by decide)
  | @swap n a b c _ _ i =>
    rw [h.commutative b a] at i
    rw [← (h.neutral c).1, ← h.self (f a b), ← h.associative, ← i, h.self]
  | both _ _ i j => rw [i k, j k]; exact h.self e⟩
end Odbas.Halves

/-! ### The least and the greatest element, which behave as false and true -/

namespace Odbas.Ends
variable {L : Type*}

/-- False is the least element, and true the greatest. -/
def put [Top L] [Bot L] (b : Bool) : L := if b then ⊤ else ⊥

section
variable [HeytingAlgebra L] (h : (⊥ : L) ≠ ⊤)
include h
theorem injective {a b : Bool} (e : (put a : L) = put b) : a = b := by
  cases a <;> cases b <;> simp_all [put, eq_comm]
theorem meet : Part.Of ((· ⊓ ·) : L → L → L) Bool.and put := ⟨injective h, fun a b => by cases a <;> cases b <;> simp [put]⟩
theorem join : Part.Of ((· ⊔ ·) : L → L → L) Bool.or put := ⟨injective h, fun a b => by cases a <;> cases b <;> simp [put]⟩
theorem imp : Part.Of ((· ⇨ ·) : L → L → L) Bool.imp put := ⟨injective h, fun a b => by cases a <;> cases b <;> simp [put, Bool.imp]⟩
end
section
variable {L : Type*} [BooleanAlgebra L] (h : (⊥ : L) ≠ ⊤)
include h
theorem diff : Part.Of ((· \ ·) : L → L → L) Bool.nimp put := ⟨injective h, fun a b => by cases a <;> cases b <;> simp [put, Bool.nimp]⟩
theorem symmDiff : Part.Of (_root_.symmDiff : L → L → L) Bool.xor put :=
  ⟨injective h, fun a b => by cases a <;> cases b <;> simp [put]⟩
end

theorem halves {L : Type*} [BooleanAlgebra L] : Halves.Halves (_root_.symmDiff : L → L → L) ⊥ :=
  ⟨symmDiff_assoc, symmDiff_comm, fun a => ⟨symmDiff_bot a, bot_symmDiff a⟩, symmDiff_self⟩
end Odbas.Ends

/-! ### Both orders, and two elements that are not compared -/

namespace Odbas.Bounded.Order
open Endorelation
variable {L : Type*} [Lattice L] [BoundedOrder L]
theorem hasJoins : HasJoins ((· ≤ ·) : L → L → Prop) := fun a b => ⟨a ⊔ b, le_sup_left, le_sup_right, fun _ => sup_le⟩
theorem hasMeets : HasMeets ((· ≤ ·) : L → L → Prop) := fun a b => ⟨a ⊓ b, inf_le_left, inf_le_right, fun _ => le_inf⟩
theorem wellDefined_lt : Transitive ((· < ·) : L → L → Prop) := fun _ _ _ => lt_trans
end Odbas.Bounded.Order

namespace Odbas.Bounded.Strict
open Relations
variable {L : Type*} [PartialOrder L]
theorem strict : Strict ((· < ·) : L → L → Prop) := ⟨lt_irrefl, fun h k => lt_trans h k⟩
/-- Something between the least and the greatest element. -/
theorem chain [BoundedOrder L] {a : L} (b : a ≠ ⊥) (t : a ≠ ⊤) : Chain ((· < ·) : L → L → Prop) :=
  .of strict ⟨⊥, a, ⊤, bot_lt_iff_ne_bot.mpr b, lt_top_iff_ne_top.mpr t⟩
end Odbas.Bounded.Strict
