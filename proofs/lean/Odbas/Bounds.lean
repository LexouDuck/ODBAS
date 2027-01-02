import Mathlib.Order.Max
import Odbas.Unary
import Odbas.PartialUnary

/-! Functions whose results go beyond any bound. -/

namespace Odbas.Bounds
variable {S : Type*} [LinearOrder S] [NoMaxOrder S] {f : S → S} {g : S → S → Prop}

theorem not_bounded (h : ∀ n, ∃ a, n < f a) : ¬ Unary.Bounded f := fun ⟨_, n, l⟩ => by
  obtain ⟨a, k⟩ := h n; exact absurd (l a).2 (not_le.mpr k)
theorem of_surjective (h : Unary.Surjective f) : ¬ Unary.Bounded f := not_bounded fun n => by
  obtain ⟨m, k⟩ := exists_gt n; obtain ⟨a, rfl⟩ := h m; exact ⟨a, k⟩
theorem of_extensive (h : Unary.Extensive f) : ¬ Unary.Bounded f := not_bounded fun n => by
  obtain ⟨m, k⟩ := exists_gt n; exact ⟨m, k.trans_le (h m)⟩
theorem not_bounded_part (h : ∀ n, ∃ a x, g a x ∧ n < x) : ¬ PartialUnary.Bounded g := fun ⟨_, n, l⟩ => by
  obtain ⟨a, x, e, k⟩ := h n; exact absurd (l a x e).2 (not_le.mpr k)
theorem of_surjective_part (h : PartialUnary.Surjective g) : ¬ PartialUnary.Bounded g := not_bounded_part fun n => by
  obtain ⟨m, k⟩ := exists_gt n; obtain ⟨a, e⟩ := h m; exact ⟨a, m, e, k⟩

end Odbas.Bounds
