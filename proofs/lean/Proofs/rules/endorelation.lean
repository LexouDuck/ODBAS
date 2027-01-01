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

theorem symmetric_and_transitive_imp_difunctional :
    Symmetric R → Transitive R → Difunctional R := by
  grind

theorem left_unique_imp_difunctional :
    LeftUnique R → Difunctional R := by
  grind

theorem right_unique_imp_difunctional :
    RightUnique R → Difunctional R := by
  grind

theorem reflexive_and_difunctional_imp_symmetric :
    Reflexive R → Difunctional R → Symmetric R := by
  intro r d a b ab
  exact d b b a a (r b) ab (r a)

theorem reflexive_and_difunctional_imp_transitive :
    Reflexive R → Difunctional R → Transitive R := by
  intro r d a b c ab bc
  exact d a b b c ab (r b) bc

theorem symmetric_and_downward_directed_imp_upward_directed :
    Symmetric R → DownwardDirected R → UpwardDirected R := by
  intro s d a b
  have ⟨x, xa, xb⟩ := d a b
  exact ⟨x, s _ _ xa, s _ _ xb⟩

theorem symmetric_and_upward_directed_imp_downward_directed :
    Symmetric R → UpwardDirected R → DownwardDirected R := by
  intro s d a b
  have ⟨x, ax, bx⟩ := d a b
  exact ⟨x, s _ _ ax, s _ _ bx⟩

theorem upward_directed_imp_left_total :
    UpwardDirected R → LeftTotal R := by
  intro d a
  have ⟨x, ax, _⟩ := d a a
  exact ⟨x, ax⟩

theorem downward_directed_imp_right_total :
    DownwardDirected R → RightTotal R := by
  intro d a
  have ⟨x, xa, _⟩ := d a a
  exact ⟨x, xa⟩

theorem has_greatest_imp_upward_directed :
    HasGreatest R → UpwardDirected R := by
  intro ⟨m, h⟩ a b
  exact ⟨m, h a, h b⟩

theorem has_least_imp_downward_directed :
    HasLeast R → DownwardDirected R := by
  intro ⟨m, h⟩ a b
  exact ⟨m, h a, h b⟩

theorem comparable_imp_upward_directed :
    Comparable R → UpwardDirected R := by
  intro h a b
  rcases h a b with ab | ba
  · exact ⟨b, ab, (h b b).elim id id⟩
  · exact ⟨a, (h a a).elim id id, ba⟩

theorem comparable_imp_downward_directed :
    Comparable R → DownwardDirected R := by
  intro h a b
  rcases h a b with ab | ba
  · exact ⟨a, (h a a).elim id id, ab⟩
  · exact ⟨b, ba, (h b b).elim id id⟩

theorem anti_reflexive_and_has_increasing_pair_imp_empty :
    AntiReflexive R → HasIncreasingPair R → Endorelation.Empty R := by
  intro n h a b _
  have ⟨_, _, _, r⟩ := h fun _ => a
  exact n a r

theorem symmetric_and_anti_reflexive_and_difunctional_imp_anti_transitive :
    Symmetric R → AntiReflexive R → Difunctional R → AntiTransitive R := by
  intro s n d a b c ab bc ac
  exact n a (d a b c a ab (s _ _ bc) (s _ _ ac))

theorem reflexive_and_anti_reflexive_imp_empty :
    Reflexive R → AntiReflexive R → Endorelation.Empty R := by
  intro r n a b _
  exact n a (r a)

theorem reflexive_and_anti_asymmetric_imp_empty :
    Reflexive R → AntiAsymmetric R → Endorelation.Empty R := by
  intro r n a b _
  exact n a a (r a) (r a) rfl

theorem comparable_and_transitive_imp_cotransitive :
    Comparable R → Transitive R → Cotransitive R := by
  intro c t a b d ad
  exact (c a b).imp id fun ba => t _ _ _ ba ad

theorem comparable_imp_transitivity_of_incomparability :
    Comparable R → TransitivityOfIncomparability R := by
  intro c a b d h _
  exact ((c a b).elim h.1 h.2).elim

theorem reflexive_and_left_euclidean_imp_symmetric :
    Reflexive R → LeftEuclidean R → Symmetric R := by
  intro r e a b ab
  exact e b b a (r b) ab

theorem reflexive_and_right_euclidean_imp_symmetric :
    Reflexive R → RightEuclidean R → Symmetric R := by
  intro r e a b ab
  exact e a b a ab (r a)

theorem identity_imp_compatible : Identity R → Compatible R := by
  intro h n μ x y r
  have : x = y := funext fun i => (h _ _).mp (r i)
  exact (h _ _).mpr (this ▸ rfl)

theorem universal_imp_compatible : Universal R → Compatible R := by
  intro h n μ x y _
  exact h _ _

theorem compatible_imp_reflexive : Compatible R → Reflexive R := by
  intro h a
  -- a constant is an operation on nothing
  exact h 0 (fun _ => a) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)

/-- If two different elements are related, then so are any two, as a function sends the former to
the latter. -/
private theorem all (h : Compatible R) {a b : S} (n : a ≠ b) (r : R a b) (c d : S) : R c d := by
  classical
  have := h 1 (fun x => if x 0 = a then c else d) (fun _ => a) (fun _ => b) (fun _ => r)
  simpa [n.symm] using this

theorem compatible_imp_symmetric : Compatible R → Symmetric R := by
  intro h a b r
  by_cases e : a = b
  · exact e ▸ e ▸ r
  · exact all R h e r b a

theorem compatible_imp_transitive : Compatible R → Transitive R := by
  intro h a b c r s
  by_cases e : a = b
  · exact e ▸ s
  · exact all R h e r a c

theorem compatible_and_not_coreflexive_imp_universal :
    Compatible R → ¬ Coreflexive R → Universal R := by
  intro h n a b
  by_cases e : ∃ c d, R c d ∧ c ≠ d
  · obtain ⟨c, d, r, e⟩ := e; exact all R h e r a b
  · exact (n fun c d r => Classical.byContradiction fun k => e ⟨c, d, r, k⟩).elim

/-! ### When the element is the only one

For the `only_when` of `data/properties.toml`: when two elements do what the property says of one, they are
the same. -/

theorem anti_symmetric_imp_only_has_least {S : Type u} {x : S → S → Prop} (h : AntiSymmetric x) :
    ∀ m n, (∀ a, x m a) → (∀ a, x n a) → m = n := fun m n p q => h m n (p n) (q m)
theorem anti_symmetric_imp_only_has_greatest {S : Type u} {x : S → S → Prop} (h : AntiSymmetric x) :
    ∀ m n, (∀ a, x a m) → (∀ a, x a n) → m = n := fun m n p q => h m n (q m) (p n)
theorem right_unique_imp_only_left_total {S : Type u} {x : S → S → Prop} (h : RightUnique x) :
    ∀ a b c, x a b → x a c → b = c := h
theorem left_unique_imp_only_right_total {S : Type u} {x : S → S → Prop} (h : LeftUnique x) :
    ∀ a b c, x b a → x c a → b = c := fun a b c p q => h b a c p q

end rules.endorelation
