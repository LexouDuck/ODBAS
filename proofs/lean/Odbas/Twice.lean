import Odbas.Basic

/-! To refute that there is exactly one: there are two, or none. -/

namespace Odbas.Twice
variable {S : Type u} {p : S → Prop}

theorem two (a b : S) (ha : p a) (hb : p b) (n : a ≠ b) : ¬ Unique p := fun ⟨_, _, h⟩ => n ((h a ha).trans (h b hb).symm)
theorem none (h : ¬ ∃ x, p x) : ¬ Unique p := fun ⟨x, k, _⟩ => h ⟨x, k⟩

end Odbas.Twice
