import Odbas.Endorelation

/-! The rules of `data/rules.toml` for the `endorelation` kind. -/

namespace rules.endorelation
open Odbas Odbas.Endorelation
variable {S : Type u} (R : S → S → Prop)

theorem universal_imp_reflexive :
    Universal R → Reflexive R := by
  grind

theorem universal_imp_symmetric :
    Universal R → Symmetric R := by
  grind

theorem universal_imp_transitive :
    Universal R → Transitive R := by
  grind

theorem universal_imp_comparable :
    Universal R → Comparable R := by
  grind

theorem identity_imp_reflexive :
    Identity R → Reflexive R := by
  grind

theorem identity_imp_coreflexive :
    Identity R → Coreflexive R := by
  grind

theorem reflexive_and_coreflexive_imp_identity :
    Reflexive R → Coreflexive R → Identity R := by
  grind

theorem identity_imp_one_to_one :
    Identity R → OneToOne R := by
  grind

theorem empty_imp_anti_reflexive :
    Endorelation.Empty R → AntiReflexive R := by
  grind

theorem empty_imp_asymmetric :
    Endorelation.Empty R → Asymmetric R := by
  grind

theorem empty_imp_transitive :
    Endorelation.Empty R → Transitive R := by
  grind

theorem empty_imp_anti_transitive :
    Endorelation.Empty R → AntiTransitive R := by
  grind

theorem empty_imp_cotransitive :
    Endorelation.Empty R → Cotransitive R := by
  grind

theorem empty_imp_well_founded :
    Endorelation.Empty R → Endorelation.WellFounded R := by
  intro h Z ⟨x, hx⟩
  exact ⟨x, hx, fun n _ => h n x⟩

theorem empty_imp_one_to_one :
    Endorelation.Empty R → OneToOne R := by
  grind

theorem empty_imp_coreflexive :
    Endorelation.Empty R → Coreflexive R := by
  grind

theorem empty_imp_anti_coreflexive :
    Endorelation.Empty R → AntiCoreflexive R := by
  grind

theorem anti_identity_imp_anti_reflexive :
    AntiIdentity R → AntiReflexive R := by
  grind

theorem anti_identity_imp_symmetric :
    AntiIdentity R → Symmetric R := by
  grind

theorem anti_reflexive_imp_anti_coreflexive :
    AntiReflexive R → AntiCoreflexive R := by
  grind

theorem anti_coreflexive_imp_anti_reflexive :
    AntiCoreflexive R → AntiReflexive R := by
  grind

theorem anti_coreflexive_imp_anti_asymmetric :
    AntiCoreflexive R → AntiAsymmetric R := by
  grind

theorem reflexive_imp_quasi_reflexive :
    Reflexive R → QuasiReflexive R := by
  grind

theorem reflexive_imp_left_total :
    Reflexive R → LeftTotal R := by
  exact fun h a => ⟨a, h a⟩

theorem reflexive_imp_right_total :
    Reflexive R → RightTotal R := by
  exact fun h a => ⟨a, h a⟩

theorem reflexive_imp_dense :
    Reflexive R → Dense R := by
  grind

theorem coreflexive_imp_symmetric :
    Coreflexive R → Symmetric R := by
  grind

theorem coreflexive_imp_transitive :
    Coreflexive R → Transitive R := by
  grind

theorem coreflexive_imp_anti_symmetric :
    Coreflexive R → AntiSymmetric R := by
  grind

theorem coreflexive_imp_quasi_reflexive :
    Coreflexive R → QuasiReflexive R := by
  grind

theorem symmetric_and_anti_symmetric_imp_coreflexive :
    Symmetric R → AntiSymmetric R → Coreflexive R := by
  grind

theorem symmetric_and_transitive_imp_quasi_reflexive :
    Symmetric R → Transitive R → QuasiReflexive R := by
  grind

theorem symmetric_and_transitive_imp_left_euclidean :
    Symmetric R → Transitive R → LeftEuclidean R := by
  grind

theorem symmetric_and_transitive_imp_right_euclidean :
    Symmetric R → Transitive R → RightEuclidean R := by
  grind

theorem symmetric_and_left_total_imp_right_total :
    Symmetric R → LeftTotal R → RightTotal R := by
  exact fun s h a => (h a).imp fun _ h => s _ _ h

theorem symmetric_and_right_total_imp_left_total :
    Symmetric R → RightTotal R → LeftTotal R := by
  exact fun s h a => (h a).imp fun _ h => s _ _ h

theorem symmetric_and_left_unique_imp_right_unique :
    Symmetric R → LeftUnique R → RightUnique R := by
  grind

theorem symmetric_and_right_unique_imp_left_unique :
    Symmetric R → RightUnique R → LeftUnique R := by
  grind

theorem symmetric_and_left_euclidean_imp_transitive :
    Symmetric R → LeftEuclidean R → Transitive R := by
  grind

theorem symmetric_and_right_euclidean_imp_transitive :
    Symmetric R → RightEuclidean R → Transitive R := by
  grind

theorem symmetric_and_left_quasi_reflexive_imp_right_quasi_reflexive :
    Symmetric R → LeftQuasiReflexive R → RightQuasiReflexive R := by
  grind

theorem symmetric_and_right_quasi_reflexive_imp_left_quasi_reflexive :
    Symmetric R → RightQuasiReflexive R → LeftQuasiReflexive R := by
  grind

theorem symmetric_imp_quasi_transitive :
    Symmetric R → QuasiTransitive R := by
  grind

theorem transitive_imp_quasi_transitive :
    Transitive R → QuasiTransitive R := by
  grind

theorem asymmetric_imp_anti_reflexive :
    Asymmetric R → AntiReflexive R := by
  grind

theorem asymmetric_imp_anti_symmetric :
    Asymmetric R → AntiSymmetric R := by
  grind

theorem anti_symmetric_and_anti_reflexive_imp_asymmetric :
    AntiSymmetric R → AntiReflexive R → Asymmetric R := by
  grind

theorem transitive_and_anti_reflexive_imp_asymmetric :
    Transitive R → AntiReflexive R → Asymmetric R := by
  grind

theorem anti_transitive_imp_anti_reflexive :
    AntiTransitive R → AntiReflexive R := by
  grind

theorem well_founded_imp_asymmetric :
    Endorelation.WellFounded R → Asymmetric R := by
  intro h a b ab ba
  have ⟨m, hm, n⟩ := h (fun x => x = a ∨ x = b) ⟨a, .inl rfl⟩
  cases hm with
  | inl e => exact n b (.inr rfl) (e ▸ ba)
  | inr e => exact n a (.inl rfl) (e ▸ ab)

theorem comparable_imp_reflexive :
    Comparable R → Reflexive R := by
  grind

theorem comparable_imp_complete :
    Comparable R → Complete R := by
  grind

theorem complete_and_reflexive_imp_comparable :
    Complete R → Reflexive R → Comparable R := by
  grind

theorem incomparable_imp_empty :
    Incomparable R → Endorelation.Empty R := by
  grind

theorem empty_imp_incomparable :
    Endorelation.Empty R → Incomparable R := by
  grind

theorem trichotomous_imp_asymmetric :
    Trichotomous R → Asymmetric R := by
  grind

theorem trichotomous_imp_complete :
    Trichotomous R → Complete R := by
  grind

theorem asymmetric_and_complete_imp_trichotomous :
    Asymmetric R → Complete R → Trichotomous R := by
  grind

theorem right_euclidean_imp_right_quasi_reflexive :
    RightEuclidean R → RightQuasiReflexive R := by
  grind

theorem left_euclidean_imp_left_quasi_reflexive :
    LeftEuclidean R → LeftQuasiReflexive R := by
  grind

theorem subsets_have_least_imp_comparable :
    SubsetsHaveLeast R → Comparable R := by
  intro h a b
  have ⟨m, hm, n⟩ := h (fun x => x = a ∨ x = b) ⟨a, .inl rfl⟩
  cases hm with
  | inl e => exact .inl (e ▸ n b (.inr rfl))
  | inr e => exact .inr (e ▸ n a (.inl rfl))

theorem complete_and_transitive_imp_ferrers :
    Complete R → Transitive R → Ferrers R := by
  grind

theorem complete_and_transitive_imp_semitransitive :
    Complete R → Transitive R → Semitransitive R := by
  grind

theorem asymmetric_and_cotransitive_imp_ferrers :
    Asymmetric R → Cotransitive R → Ferrers R := by
  grind

theorem asymmetric_and_cotransitive_imp_semitransitive :
    Asymmetric R → Cotransitive R → Semitransitive R := by
  grind

theorem anti_reflexive_and_ferrers_imp_transitive :
    AntiReflexive R → Ferrers R → Transitive R := by
  grind

theorem empty_imp_ferrers :
    Endorelation.Empty R → Ferrers R := by
  grind

theorem empty_imp_semitransitive :
    Endorelation.Empty R → Semitransitive R := by
  grind

end rules.endorelation
