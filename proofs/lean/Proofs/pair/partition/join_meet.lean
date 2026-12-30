import Odbas.Partitions

/-! (Part(X), ∨, ∧) -/

namespace pair.partition.join_meet
open Odbas

open Partitions

theorem left_distributive :
    ¬ ∀ (X : Type), Pair.LeftDistributive ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) (· ⊓ ·) :=
  fun h => a_bot <| by
  have := h _ a b c
  beta_reduce at this
  rwa [join_bc, meet_ab, meet_ac, inf_top_eq, sup_idem] at this

theorem modular :
    ¬ ∀ (X : Type), Pair.Modular ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) (· ⊓ ·) :=
  fun h => qp <| by
  have := h _ q r p
  beta_reduce at this
  rw [inf_eq_right.mpr pq, join_rp, meet_qr, inf_top_eq, bot_sup_eq] at this
  exact this.le

theorem absorptive :
    ∀ (X : Type), Pair.Absorptive ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) (· ⊓ ·) :=
  fun _ => Bounded.Both.absorptive

theorem annihilating :
    ∀ (X : Type), Pair.Annihilating ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) (· ⊓ ·) :=
  fun _ => Bounded.Both.annihilating

theorem anticommutative :
    ¬ ∀ (X : Type), Pair.Anticommutative ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) (· ⊓ ·) :=
  fun h => Bounded.Both.not_anticommutative bool_ne (h Bool)

theorem non_trivial :
    ¬ ∀ (X : Type), Pair.NonTrivial ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) (· ⊓ ·) :=
  fun h => Bounded.Both.not_nonTrivial (Setoid.eq_top_iff.mpr fun x => x.elim) (h Empty)

theorem no_zero_divisors :
    ¬ ∀ (X : Type), Pair.NoZeroDivisors ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) (· ⊓ ·) :=
  fun h => Bounded.Both.not_noZeroDivisors meet_ab a_bot b_bot (h _)

theorem non_zero_inversible :
    ¬ ∀ (X : Type), Pair.NonZeroInversible ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) (· ⊓ ·) :=
  fun h => Bounded.Both.not_nonZeroInversible a_bot a_top (h _)

theorem complemented :
    ∀ (X : Type), Pair.Complemented ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) (· ⊓ ·) :=
  fun _ => Partitions.complemented

end pair.partition.join_meet
