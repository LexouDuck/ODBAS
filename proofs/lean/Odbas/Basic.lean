/-! Small things that core Lean lacks, so that `decide` works on finite structures. -/

namespace Odbas

/-- Exactly one `x` satisfies `p` (Mathlib writes this `∃!`). -/
abbrev Unique {S : Type u} (p : S → Prop) : Prop := ∃ x, p x ∧ ∀ y, p y → y = x

/-- Read a Boolean-valued operation as a relation. -/
abbrev rel {S : Type u} (f : S → S → Bool) : S → S → Prop := fun a b => f a b = true

instance decForallUnit (p : Unit → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (p ()) ⟨fun h _ => h, fun h => h ()⟩
instance decExistsUnit (p : Unit → Prop) [DecidablePred p] : Decidable (∃ x, p x) :=
  decidable_of_iff (p ()) ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
instance decForallEmpty (p : Empty → Prop) : Decidable (∀ x, p x) := isTrue nofun
instance decExistsEmpty (p : Empty → Prop) : Decidable (∃ x, p x) := isFalse nofun

end Odbas
