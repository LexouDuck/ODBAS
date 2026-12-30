import Odbas
import Odbas.Partitions

/-! (Part(X), id) -/

namespace unary.partition.id
open Odbas

theorem well_defined : ∀ (X : Type), Unary.WellDefined (id : Setoid X → Setoid X) :=
  fun _ => fun _ _ h => h

theorem closed : ∀ (X : Type), Unary.Closed (id : Setoid X → Setoid X) :=
  fun _ => fun _ => ⟨_, rfl⟩

theorem has_fixed_point : ∀ (X : Type), Unary.HasFixedPoint (id : Setoid X → Setoid X) :=
  fun _ => ⟨⊤, rfl⟩

theorem identity : ∀ (X : Type), Unary.Identity (id : Setoid X → Setoid X) :=
  fun _ => fun _ => rfl

theorem constant : ¬ ∀ (X : Type), Unary.Constant (id : Setoid X → Setoid X) :=
  fun h => Partitions.bool_ne.symm (h Bool ((⊤ : Setoid Bool)) (⊥))

theorem unipotent : ¬ ∀ (X : Type), Unary.Unipotent (id : Setoid X → Setoid X) :=
  fun h => Partitions.bool_ne.symm (h Bool ((⊤ : Setoid Bool)) (⊥))

end unary.partition.id
