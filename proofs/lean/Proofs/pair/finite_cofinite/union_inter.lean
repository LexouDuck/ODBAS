import Odbas
import Odbas.FiniteCofinite
import Odbas.FiniteCofiniteFacts

/-! (FC(ℕ), ∪, ∩) -/

namespace pair.finite_cofinite.union_inter
open Odbas

theorem left_distributive :
    Pair.LeftDistributive ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) (· ⊓ ·) :=
  by each_number

theorem right_distributive :
    Pair.RightDistributive ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) (· ⊓ ·) :=
  by each_number

theorem absorptive :
    Pair.Absorptive ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) (· ⊓ ·) :=
  Bounded.Both.absorptive

theorem modular :
    Pair.Modular ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) (· ⊓ ·) :=
  by each_number

theorem annihilating :
    Pair.Annihilating ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) (· ⊓ ·) :=
  Bounded.Both.annihilating

theorem anticommutative :
    ¬ Pair.Anticommutative ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) (· ⊓ ·) :=
  Bounded.Both.not_anticommutative FiniteCofinite.ne

theorem non_zero_inversible :
    ¬ Pair.NonZeroInversible ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) (· ⊓ ·) :=
  Bounded.Both.not_nonZeroInversible (FiniteCofinite.single_ne_bot 0) (FiniteCofinite.single_ne_top 0)

theorem non_trivial :
    Pair.NonTrivial ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) (· ⊓ ·) :=
  ⟨⊥, ⊤, Bounded.join.neutral, Bounded.meet.neutral, FiniteCofinite.ne'⟩

theorem no_zero_divisors :
    ¬ Pair.NoZeroDivisors ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) (· ⊓ ·) :=
  Bounded.Both.not_noZeroDivisors (show FiniteCofinite.single 0 ⊓ FiniteCofinite.single 1 = ⊥ from FiniteCofinite.ext fun x => ⟨fun ⟨h, k⟩ => absurd (h.symm.trans k) (by decide), False.elim⟩) (FiniteCofinite.single_ne_bot 0) (FiniteCofinite.single_ne_bot 1)

theorem complemented :
    Pair.Complemented ((· ⊔ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) (· ⊓ ·) :=
  ⟨⊥, ⊤, Bounded.join.neutral, Bounded.meet.neutral, fun a => ⟨aᶜ, by simp, by simp⟩⟩

end pair.finite_cofinite.union_inter
