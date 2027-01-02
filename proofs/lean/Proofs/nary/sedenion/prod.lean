import Odbas.ListSums

/-! (𝕊, ∏) -/

namespace nary.sedenion.prod
open Odbas

theorem closed : Nary.Closed (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  PairProduct.closed

theorem well_defined : Nary.WellDefined (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  PairProduct.wellDefined

theorem associative : ¬ Nary.Associative (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  PairProduct.not_associative Sedenion.not_associative

theorem flexible : Nary.Flexible (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  PairProduct.flexible Sedenion.flexible

theorem commutative : ¬ Nary.Commutative (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  PairProduct.not_commutative Sedenion.not_commutative

theorem unital : Nary.Unital (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  PairProduct.unital

theorem idempotent : ¬ Nary.Idempotent (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  PairProduct.not_idempotent

theorem cancellative : ¬ Nary.Cancellative (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  PairProduct.not_cancellative

theorem inversible : ¬ Nary.Inversible (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  PairProduct.not_inversible

theorem anticommutative :
    ¬ Nary.Anticommutative (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  PairProduct.not_anticommutative

theorem absorbant : Nary.Absorbant (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  PairProduct.absorbant

theorem medial : ¬ Nary.Medial (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  fun h => by
    -- 1, i, j, 1 in two rows: i × j, and by columns: j × i
    have h := h 1 1 fun a b => if a = b then 1 else if a = 0 then (⟨⟨⟨0, 1, 0, 0⟩, 0⟩, 0⟩ : Odbas.Sedenion) else (⟨⟨⟨0, 0, 1, 0⟩, 0⟩, 0⟩ : Odbas.Sedenion)
    have h : (⟨⟨⟨0, 1, 0, 0⟩, 0⟩, 0⟩ : Odbas.Sedenion) * ⟨⟨⟨0, 0, 1, 0⟩, 0⟩, 0⟩ = ⟨⟨⟨0, 0, 1, 0⟩, 0⟩, 0⟩ * ⟨⟨⟨0, 1, 0, 0⟩, 0⟩, 0⟩ := by simpa [List.ofFn_succ] using h
    have h := congrArg (·.1.1.imK) h
    norm_num at h

theorem near_unanimity : ¬ Nary.NearUnanimity (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  fun h => one_ne_zero (α := Odbas.Sedenion) (by simpa [List.replicate] using (h 1 0 2 0 (Nat.le_refl 2)).symm)

theorem malcev : ¬ Nary.Malcev (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  fun h => one_ne_zero (α := Odbas.Sedenion) (by simpa using (h 0 1).1.symm)

theorem cyclic : ¬ Nary.Cyclic (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  fun h => Sedenion.not_commutative fun a b => by simpa using h a [b]

theorem conical : ¬ Nary.Conical (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  fun ⟨e, n, h⟩ => by
  obtain rfl : e = 1 := by simpa using (n.1 1).2
  have h := h [-1, -1] (List.cons_ne_nil _ _) (by simp) (-1) (.head _)
  have k : (1 + 1) • (1 : Sedenion) = 0 := by rw [succ_nsmul, one_nsmul]; exact eq_neg_iff_add_eq_zero.mp h.symm
  exact Hypercomplex.nsmul_ne 1 k

end nary.sedenion.prod
