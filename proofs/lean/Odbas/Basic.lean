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

/-- For a type whose elements can be listed: `decide` can try each of them. Each such type says so by
itself, since an instance for all types would be tried everywhere. -/
abbrev decForall {S : Type u} (all : List S) (complete : ∀ x, x ∈ all) (p : S → Prop) [DecidablePred p] :
    Decidable (∀ x, p x) :=
  decidable_of_iff (∀ x ∈ all, p x) ⟨fun h x => h x (complete x), fun h x _ => h x⟩
abbrev decExists {S : Type u} (all : List S) (complete : ∀ x, x ∈ all) (p : S → Prop) [DecidablePred p] :
    Decidable (∃ x, p x) :=
  decidable_of_iff (∃ x ∈ all, p x) ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, complete x, h⟩⟩

end Odbas
