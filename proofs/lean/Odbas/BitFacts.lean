import Mathlib.Data.Bool.Basic
import Odbas.Bits
import Odbas.BooleanLattices
import Odbas.Lists
import Odbas.Terms

/-! What the proofs about rows of bits share. -/

namespace Odbas.Bits
variable {n : ℕ}

/-- The same bit everywhere. -/
def all (b : _root_.Bool) : Bits n := fun _ => b
theorem all_injective [NeZero n] {a b : _root_.Bool} (h : (all a : Bits n) = all b) : a = b := congrFun h 0
theorem ne [NeZero n] : (⊥ : Bits n) ≠ ⊤ := fun h => Bool.false_ne_true (congrFun h 0)
theorem ne' [NeZero n] : (⊤ : Bits n) ≠ ⊥ := ne.symm
/-- What fails for one bit fails for a row of them. -/
theorem single [NeZero n] (f : _root_.Bool → _root_.Bool → _root_.Bool) : Part.Of (each f : Bits n → Bits n → Bits n) f all := ⟨all_injective, fun _ _ => rfl⟩

theorem and : Bounded.Bounded (each Bool.and : Bits n → Bits n → Bits n) ⊤ ⊥ := Bounded.meet
theorem or : Bounded.Bounded (each Bool.or : Bits n → Bits n → Bits n) ⊥ ⊤ := Bounded.join
theorem xor : Halves.Halves (each Bool.xor : Bits n → Bits n → Bits n) ⊥ :=
  ⟨fun _ _ _ => funext fun _ => Bool.xor_assoc _ _ _, fun _ _ => funext fun _ => Bool.xor_comm _ _,
    fun _ => ⟨funext fun _ => Bool.xor_false _, funext fun _ => Bool.false_xor _⟩, fun _ => funext fun _ => Bool.xor_self _⟩
theorem iff : Halves.Halves (each Odbas.Bool.iff : Bits n → Bits n → Bits n) ⊤ :=
  ⟨fun a b c => funext fun i => (show ∀ a b c, Odbas.Bool.iff (Odbas.Bool.iff a b) c = Odbas.Bool.iff a (Odbas.Bool.iff b c) by decide) (a i) (b i) (c i),
    fun a b => funext fun i => (show ∀ a b, Odbas.Bool.iff a b = Odbas.Bool.iff b a by decide) (a i) (b i),
    fun a => ⟨funext fun i => (show ∀ a, Odbas.Bool.iff a true = a by decide) (a i), funext fun i => (show ∀ a, Odbas.Bool.iff true a = a by decide) (a i)⟩,
    fun a => funext fun i => (show ∀ a, Odbas.Bool.iff a a = true by decide) (a i)⟩

/-- The first two bits, when there are only two, change places. -/
def flip (a : Bits 2) : Bits 2 := fun i => a (1 - i)
theorem flip_flip (a : Bits 2) : flip (flip a) = a := funext fun i => congrArg a (by revert i; decide)
theorem not_rigid (f : _root_.Bool → _root_.Bool → _root_.Bool) : ¬ Binary.Rigid (each f : Bits 2 → Bits 2 → Bits 2) := fun h =>
  absurd (congrFun (h flip flip flip_flip flip_flip (fun _ _ => rfl) fun i => i = 0) 0) (by decide)
/-- With two bits that are the same, one only makes two bits that are the same. -/
theorem not_complete (f : _root_.Bool → _root_.Bool → _root_.Bool) : ¬ Binary.FunctionallyComplete (each f : Bits 2 → Bits 2 → Bits 2) :=
  Terms.not_complete (fun a => a 0 = a 1) (z := all true) (b := fun i => i = 0) rfl (fun _ _ h k => congrArg₂ f h k) (by decide)
theorem power (f : _root_.Bool → _root_.Bool → _root_.Bool) (a : Bits n) (k : ℕ) (i : Fin n) : Binary.power (each f) a k i = Binary.power f (a i) k := by
  induction k with
  | zero => rfl
  | succ k h => exact congrArg (f · (a i)) h

theorem le_iff (a b : Bits n) : le a b ↔ a ≤ b := Iff.rfl

end Odbas.Bits
