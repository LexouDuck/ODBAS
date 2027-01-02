import Odbas
import Odbas.FiniteCofinite
import Odbas.FiniteCofiniteFacts

/-! (FC(ℕ), ▵, ∩) -/

namespace pair.finite_cofinite.symm_diff_inter
open Odbas

theorem left_distributive :
    Pair.LeftDistributive (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) (· ⊓ ·) :=
  by each_number

theorem right_distributive :
    Pair.RightDistributive (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) (· ⊓ ·) :=
  by each_number

theorem absorptive :
    ¬ Pair.Absorptive (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) (· ⊓ ·) :=
  fun h => FiniteCofinite.ne (by simpa using (h ⊤ ⊤).1)

theorem modular :
    Pair.Modular (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) (· ⊓ ·) :=
  by each_number

theorem annihilating :
    Pair.Annihilating (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) (· ⊓ ·) :=
  ⟨⊥, fun a => ⟨⟨(Ends.halves.neutral a).2, (Ends.halves.neutral a).1⟩, Bounded.meet.takes a, Bounded.taken Bounded.meet a⟩⟩

theorem non_zero_inversible :
    ¬ Pair.NonZeroInversible (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) (· ⊓ ·) :=
  fun ⟨z, e, _, n, m, k⟩ => by
  obtain rfl := Halves.only Ends.halves fun a => ⟨(n a).2, (n a).1⟩
  obtain rfl := Bounded.only Bounded.meet fun a => ⟨(m a).2, (m a).1⟩
  obtain ⟨b, i, _⟩ := k _ (FiniteCofinite.single_ne_bot 0)
  exact FiniteCofinite.single_ne_top 0 (top_le_iff.mp (i ▸ inf_le_left))

theorem non_trivial :
    Pair.NonTrivial (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) (· ⊓ ·) :=
  ⟨⊥, ⊤, Ends.halves.neutral, Bounded.meet.neutral, FiniteCofinite.ne'⟩

theorem no_zero_divisors :
    ¬ Pair.NoZeroDivisors (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) (· ⊓ ·) :=
  fun ⟨z, n, k⟩ => by
  obtain rfl := Halves.only Ends.halves n
  exact (k _ _ (show FiniteCofinite.single 0 ⊓ FiniteCofinite.single 1 = ⊥ from FiniteCofinite.ext fun x => ⟨fun ⟨h, k⟩ => absurd (h.symm.trans k) (by decide), False.elim⟩)).elim (FiniteCofinite.single_ne_bot 0) (FiniteCofinite.single_ne_bot 1)

theorem complemented :
    Pair.Complemented (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) (· ⊓ ·) :=
  ⟨⊥, ⊤, Ends.halves.neutral, Bounded.meet.neutral, fun a => ⟨aᶜ, by simp, by simp⟩⟩

theorem anticommutative :
    Pair.Anticommutative (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) (· ⊓ ·) :=
  ⟨⊥, fun a => ⟨by simp, by simp⟩, fun a b => by simp [inf_comm b]⟩

end pair.finite_cofinite.symm_diff_inter
