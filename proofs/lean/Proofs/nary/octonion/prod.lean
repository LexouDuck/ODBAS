import Odbas.ListSums

/-! (𝕆, ∏) -/

namespace nary.octonion.prod
open Odbas

theorem closed : Nary.Closed (List.prod : List Odbas.Octonion → Odbas.Octonion) :=
  PairProduct.closed

theorem well_defined : Nary.WellDefined (List.prod : List Odbas.Octonion → Odbas.Octonion) :=
  PairProduct.wellDefined

theorem associative : ¬ Nary.Associative (List.prod : List Odbas.Octonion → Odbas.Octonion) :=
  PairProduct.not_associative Octonion.not_associative

theorem flexible : Nary.Flexible (List.prod : List Odbas.Octonion → Odbas.Octonion) :=
  PairProduct.flexible Octonion.flexible

theorem commutative : ¬ Nary.Commutative (List.prod : List Odbas.Octonion → Odbas.Octonion) :=
  PairProduct.not_commutative Octonion.not_commutative

theorem unital : Nary.Unital (List.prod : List Odbas.Octonion → Odbas.Octonion) :=
  PairProduct.unital

theorem idempotent : ¬ Nary.Idempotent (List.prod : List Odbas.Octonion → Odbas.Octonion) :=
  PairProduct.not_idempotent

theorem cancellative : ¬ Nary.Cancellative (List.prod : List Odbas.Octonion → Odbas.Octonion) :=
  PairProduct.not_cancellative

theorem inversible : ¬ Nary.Inversible (List.prod : List Odbas.Octonion → Odbas.Octonion) :=
  PairProduct.not_inversible

theorem anticommutative :
    ¬ Nary.Anticommutative (List.prod : List Odbas.Octonion → Odbas.Octonion) :=
  PairProduct.not_anticommutative

theorem absorbant : Nary.Absorbant (List.prod : List Odbas.Octonion → Odbas.Octonion) :=
  PairProduct.absorbant

theorem medial : ¬ Nary.Medial (List.prod : List Odbas.Octonion → Odbas.Octonion) :=
  fun h => by
    -- 1, i, j, 1 in two rows: i × j, and by columns: j × i
    have h := h 1 1 fun a b => if a = b then 1 else if a = 0 then (⟨⟨0, 1, 0, 0⟩, 0⟩ : Odbas.Octonion) else (⟨⟨0, 0, 1, 0⟩, 0⟩ : Odbas.Octonion)
    have h : (⟨⟨0, 1, 0, 0⟩, 0⟩ : Odbas.Octonion) * ⟨⟨0, 0, 1, 0⟩, 0⟩ = ⟨⟨0, 0, 1, 0⟩, 0⟩ * ⟨⟨0, 1, 0, 0⟩, 0⟩ := by simpa [List.ofFn_succ] using h
    have h := congrArg (·.1.imK) h
    norm_num at h

end nary.octonion.prod
