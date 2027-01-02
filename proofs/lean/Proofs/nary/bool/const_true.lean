import Odbas
import Odbas.Nary

/-! (𝔹, ⊤) -/

namespace nary.bool.const_true
open Odbas

theorem closed : Nary.Closed (fun _ => true : List Bool → Bool) := fun _ _ => ⟨_, rfl⟩

theorem well_defined : Nary.WellDefined (fun _ => true : List Bool → Bool) := fun _ _ _ => rfl

theorem associative : Nary.Associative (fun _ => true : List Bool → Bool) := fun _ _ _ _ => rfl

theorem commutative : Nary.Commutative (fun _ => true : List Bool → Bool) := fun _ _ _ => rfl

theorem unital : ¬ Nary.Unital (fun _ => true : List Bool → Bool) :=
  fun ⟨_, n, _⟩ => Bool.noConfusion (n.1 false).1

theorem inversible : ¬ Nary.Inversible (fun _ => true : List Bool → Bool) :=
  fun ⟨_, n, _⟩ => Bool.noConfusion (n.1 false).1

theorem anticommutative : ¬ Nary.Anticommutative (fun _ => true : List Bool → Bool) :=
  fun ⟨_, n, _⟩ => Bool.noConfusion (n.1 false).1

theorem cancellative : ¬ Nary.Cancellative (fun _ => true : List Bool → Bool) :=
  fun h => Bool.noConfusion (h [] [] true false rfl)

theorem idempotent : ¬ Nary.Idempotent (fun _ => true : List Bool → Bool) :=
  fun h => Bool.noConfusion (h false 0)

theorem absorbant : Nary.Absorbant (fun _ => true : List Bool → Bool) := ⟨true, fun _ _ => rfl⟩

theorem barycentrically_associative :
    Nary.BarycentricallyAssociative (fun _ => true : List Bool → Bool) :=
  fun _ _ _ _ => rfl

theorem totally_symmetric : Nary.TotallySymmetric (fun _ => true : List Bool → Bool) :=
  fun _ _ _ _ _ => rfl

theorem near_unanimity : ¬ Nary.NearUnanimity (fun _ => true : List Bool → Bool) :=
  fun h => absurd (h false false 2 0 (Nat.le_refl 2)) (by decide)

theorem malcev : ¬ Nary.Malcev (fun _ => true : List Bool → Bool) :=
  fun h => absurd (h false false).1 (by decide)

end nary.bool.const_true
