import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.NthRewrite
import Odbas.Endorelation

/-! The rules of `data/rules.toml` for the `endorelation` kind. -/

namespace rules.endorelation
open Odbas Odbas.Endorelation
variable {S : Type u} (R : S → S → Prop)

theorem universal_imp_reflexive :
    Universal R → Reflexive R := by
  grind

theorem universal_imp_symmetric :
    Universal R → Endorelation.Symmetric R := by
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
    AntiIdentity R → Endorelation.Symmetric R := by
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
    Coreflexive R → Endorelation.Symmetric R := by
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
    Endorelation.Symmetric R → AntiSymmetric R → Coreflexive R := by
  grind

theorem symmetric_and_transitive_imp_quasi_reflexive :
    Endorelation.Symmetric R → Transitive R → QuasiReflexive R := by
  grind

theorem symmetric_and_transitive_imp_left_euclidean :
    Endorelation.Symmetric R → Transitive R → LeftEuclidean R := by
  grind

theorem symmetric_and_transitive_imp_right_euclidean :
    Endorelation.Symmetric R → Transitive R → RightEuclidean R := by
  grind

theorem symmetric_and_left_total_imp_right_total :
    Endorelation.Symmetric R → LeftTotal R → RightTotal R := by
  exact fun s h a => (h a).imp fun _ h => s _ _ h

theorem symmetric_and_right_total_imp_left_total :
    Endorelation.Symmetric R → RightTotal R → LeftTotal R := by
  exact fun s h a => (h a).imp fun _ h => s _ _ h

theorem symmetric_and_left_unique_imp_right_unique :
    Endorelation.Symmetric R → LeftUnique R → RightUnique R := by
  grind

theorem symmetric_and_right_unique_imp_left_unique :
    Endorelation.Symmetric R → RightUnique R → LeftUnique R := by
  grind

theorem symmetric_and_left_euclidean_imp_transitive :
    Endorelation.Symmetric R → LeftEuclidean R → Transitive R := by
  grind

theorem symmetric_and_right_euclidean_imp_transitive :
    Endorelation.Symmetric R → RightEuclidean R → Transitive R := by
  grind

theorem symmetric_and_left_quasi_reflexive_imp_right_quasi_reflexive :
    Endorelation.Symmetric R → LeftQuasiReflexive R → RightQuasiReflexive R := by
  grind

theorem symmetric_and_right_quasi_reflexive_imp_left_quasi_reflexive :
    Endorelation.Symmetric R → RightQuasiReflexive R → LeftQuasiReflexive R := by
  grind

theorem symmetric_imp_quasi_transitive :
    Endorelation.Symmetric R → QuasiTransitive R := by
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
    Endorelation.Symmetric R → Transitive R → Difunctional R := by
  grind

theorem left_unique_imp_difunctional :
    LeftUnique R → Difunctional R := by
  grind

theorem right_unique_imp_difunctional :
    RightUnique R → Difunctional R := by
  grind

theorem reflexive_and_difunctional_imp_symmetric :
    Reflexive R → Difunctional R → Endorelation.Symmetric R := by
  intro r d a b ab
  exact d b b a a (r b) ab (r a)

theorem reflexive_and_difunctional_imp_transitive :
    Reflexive R → Difunctional R → Transitive R := by
  intro r d a b c ab bc
  exact d a b b c ab (r b) bc

theorem symmetric_and_downward_directed_imp_upward_directed :
    Endorelation.Symmetric R → DownwardDirected R → UpwardDirected R := by
  intro s d a b
  have ⟨x, xa, xb⟩ := d a b
  exact ⟨x, s _ _ xa, s _ _ xb⟩

theorem symmetric_and_upward_directed_imp_downward_directed :
    Endorelation.Symmetric R → UpwardDirected R → DownwardDirected R := by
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
    Endorelation.Symmetric R → AntiReflexive R → Difunctional R → AntiTransitive R := by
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
    Reflexive R → LeftEuclidean R → Endorelation.Symmetric R := by
  intro r e a b ab
  exact e b b a (r b) ab

theorem reflexive_and_right_euclidean_imp_symmetric :
    Reflexive R → RightEuclidean R → Endorelation.Symmetric R := by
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

theorem compatible_imp_symmetric : Compatible R → Endorelation.Symmetric R := by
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

/-! ### Steps, one after another -/

theorem symmetric_and_transitive_imp_circular : Endorelation.Symmetric R → Transitive R → Circular R :=
  fun s t _ _ _ h k => s _ _ (t _ _ _ h k)
theorem reflexive_and_circular_imp_symmetric : Reflexive R → Circular R → Endorelation.Symmetric R :=
  fun r c a b h => c a a b (r a) h
theorem symmetric_and_circular_imp_transitive : Endorelation.Symmetric R → Circular R → Transitive R :=
  fun s c _ _ _ h k => s _ _ (c _ _ _ h k)
theorem acyclic_imp_asymmetric : Acyclic R → Asymmetric R := fun h a _ k l => h a (.tail (.single k) l)
theorem transitive_and_anti_reflexive_imp_acyclic : Transitive R → AntiReflexive R → Acyclic R := fun t r a h => by
  have all {b} (k : Relation.TransGen R a b) : R a b := by
    induction k with
    | single k => exact k
    | tail _ k ih => exact t _ _ _ ih k
  exact r a (all h)
theorem well_founded_imp_acyclic : Endorelation.WellFounded R → Acyclic R := fun w a h => by
  -- the elements on a loop
  obtain ⟨m, ⟨ma, am⟩, k⟩ := w (fun x => Relation.TransGen R x a ∧ Relation.TransGen R a x) ⟨a, h, h⟩
  cases am with
  | single l => exact k a ⟨h, h⟩ l
  | tail l n => exact k _ ⟨.head n ma, l⟩ n
theorem conversely_well_founded_imp_acyclic : ConverselyWellFounded R → Acyclic R := fun w a h => by
  obtain ⟨m, ⟨ma, am⟩, k⟩ := w (fun x => Relation.TransGen R x a ∧ Relation.TransGen R a x) ⟨a, h, h⟩
  obtain ⟨n, l, na⟩ := Relation.TransGen.head'_iff.mp ma
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp na with e | na
  · exact k a ⟨h, h⟩ (e ▸ l)
  · exact k n ⟨na, .tail am l⟩ l
theorem empty_imp_conversely_well_founded : Empty R → ConverselyWellFounded R :=
  fun h _ ⟨x, k⟩ => ⟨x, k, fun n _ => h x n⟩
private theorem back (s : Endorelation.Symmetric R) {a b : S} (h : Relation.TransGen R a b) :
    Relation.TransGen R b a := by
  induction h with
  | single h => exact .single (s _ _ h)
  | tail _ h ih => exact .head (s _ _ h) ih
theorem symmetric_imp_confluent : Endorelation.Symmetric R → Confluent R := fun s a _ _ h k =>
  ⟨a, h.imp Eq.symm (back R s), k.imp Eq.symm (back R s)⟩
theorem upward_directed_imp_confluent : UpwardDirected R → Confluent R := fun u _ b c _ _ =>
  (u b c).imp fun _ h => ⟨.inr (.single h.1), .inr (.single h.2)⟩

/-! ### Between two elements -/

theorem left_unique_imp_locally_finite : LeftUnique R → LocallyFinite R := fun u a b => by
  by_cases h : ∃ x, R x b
  · exact h.imp' (fun x => [x]) fun x k y _ l => List.mem_singleton.mpr (u _ _ _ l k)
  · exact ⟨[], fun x _ k => absurd ⟨x, k⟩ h⟩
theorem right_unique_imp_locally_finite : RightUnique R → LocallyFinite R := fun u a b => by
  by_cases h : ∃ x, R a x
  · exact h.imp' (fun x => [x]) fun x k y l _ => List.mem_singleton.mpr (u _ _ _ l k)
  · exact ⟨[], fun x k _ => absurd ⟨x, k⟩ h⟩
theorem anti_reflexive_and_transitive_and_dense_and_locally_finite_imp_empty :
    AntiReflexive R → Transitive R → Dense R → LocallyFinite R → Empty R := fun r t d f a b h => by
  classical
  have no : ∀ n (l : List S), l.length ≤ n → ∀ b, R a b → ¬ ∀ x, R a x → R x b → x ∈ l := by
    intro n
    induction n with
    | zero =>
      intro l e b h k
      obtain ⟨x, p, q⟩ := d a b h
      have := k x p q; rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp e)] at this; exact nomatch this
    | succ n ih =>
      intro l e b h k
      obtain ⟨x, p, q⟩ := d a b h
      -- there is one less before x
      refine ih (l.erase x) ?_ x p fun y u v => ?_
      · rw [List.length_erase_of_mem (k x p q)]; omega
      · exact (List.mem_erase_of_ne (fun e => by subst e; exact r _ v)).mpr (k y u (t _ _ _ v q))
  obtain ⟨l, k⟩ := f a b
  exact no _ l (Nat.le_refl _) b h k

/-! ### Joins, meets and bounds -/

theorem has_joins_imp_upward_directed : HasJoins R → UpwardDirected R := fun h a b =>
  (h a b).imp fun _ k => ⟨k.1, k.2.1⟩
theorem has_meets_imp_downward_directed : HasMeets R → DownwardDirected R := fun h a b =>
  (h a b).imp fun _ k => ⟨k.1, k.2.1⟩
theorem comparable_imp_has_joins : Comparable R → HasJoins R := fun h a b =>
  (h a b).elim (fun k => ⟨b, k, (h b b).elim id id, fun _ _ l => l⟩) fun k => ⟨a, (h a a).elim id id, k, fun _ l _ => l⟩
theorem comparable_imp_has_meets : Comparable R → HasMeets R := fun h a b =>
  (h a b).elim (fun k => ⟨a, (h a a).elim id id, k, fun _ l _ => l⟩) fun k => ⟨b, k, (h b b).elim id id, fun _ _ l => l⟩
theorem anti_reflexive_and_has_joins_imp_empty : AntiReflexive R → HasJoins R → Empty R := fun r h a b _ =>
  (h a b).elim fun u k => r u (k.2.2 u k.1 k.2.1)
theorem anti_reflexive_and_has_meets_imp_empty : AntiReflexive R → HasMeets R → Empty R := fun r h a b _ =>
  (h a b).elim fun u k => r u (k.2.2 u k.1 k.2.1)
theorem subsets_have_least_imp_dedekind_complete : SubsetsHaveLeast R → DedekindComplete R := fun h Z _ k =>
  h (fun u => ∀ z, Z z → R z u) k
theorem symmetric_and_transitive_imp_dedekind_complete : Endorelation.Symmetric R → Transitive R → DedekindComplete R :=
  fun s t _ ⟨x, h⟩ ⟨u, k⟩ => ⟨u, k, fun v l => t _ _ _ (s _ _ (k x h)) (l x h)⟩
theorem anti_reflexive_and_dedekind_complete_imp_empty : AntiReflexive R → DedekindComplete R → Empty R :=
  fun r h a b k => by
    obtain ⟨u, l, m⟩ := h (· = a) ⟨a, rfl⟩ ⟨b, fun _ e => e ▸ k⟩
    exact r u (m u l)

/-! ### Symmetries -/

private theorem swap [DecidableEq S] {x y : S} (h : ∀ f : S → S, (∀ a b, f a = f b → a = b) → ∀ a b, R a b ↔ R (f a) (f b)) :
    ∃ f g, Symmetry R f g ∧ f x = y :=
  ⟨Equiv.swap x y, Equiv.swap x y, ⟨Equiv.swap_swap x y |> fun _ => (Equiv.swap x y).left_inv, (Equiv.swap x y).right_inv,
    h _ fun _ _ => (Equiv.swap x y).injective.eq_iff.mp⟩, Equiv.swap_apply_left x y⟩
theorem universal_imp_homogeneous : Universal R → Homogeneous R := fun h _ _ => by
  classical exact swap R fun _ _ a b => iff_of_true (h a b) (h _ _)
theorem empty_imp_homogeneous : Empty R → Homogeneous R := fun h _ _ => by
  classical exact swap R fun _ _ a b => iff_of_false (h a b) (h _ _)
theorem identity_imp_homogeneous : Identity R → Homogeneous R := fun h _ _ => by
  classical exact swap R fun f k a b => by rw [h, h]; exact ⟨congrArg f, k a b⟩
theorem anti_identity_imp_homogeneous : AntiIdentity R → Homogeneous R := fun h _ _ => by
  classical exact swap R fun f k a b => by rw [h, h]; exact not_congr ⟨congrArg f, k a b⟩
theorem homogeneous_and_has_least_imp_universal : Homogeneous R → HasLeast R → Universal R := fun h ⟨m, k⟩ a b => by
  obtain ⟨f, g, ⟨_, r, s⟩, rfl⟩ := h m a
  rw [← r b, ← s]; exact k _
theorem homogeneous_and_has_greatest_imp_universal : Homogeneous R → HasGreatest R → Universal R :=
  fun h ⟨m, k⟩ a b => by
    obtain ⟨f, g, ⟨_, r, s⟩, rfl⟩ := h m b
    rw [← r a, ← s]; exact k _
theorem homogeneous_and_not_empty_imp_left_total : Homogeneous R → ¬ Empty R → LeftTotal R := fun h n c => by
  simp only [Endorelation.Empty, not_forall, not_not] at n
  obtain ⟨a, b, k⟩ := n
  obtain ⟨f, g, ⟨_, _, s⟩, rfl⟩ := h a c
  exact ⟨f b, (s _ _).mp k⟩
theorem homogeneous_and_not_empty_imp_right_total : Homogeneous R → ¬ Empty R → RightTotal R := fun h n c => by
  simp only [Endorelation.Empty, not_forall, not_not] at n
  obtain ⟨a, b, k⟩ := n
  obtain ⟨f, g, ⟨_, _, s⟩, rfl⟩ := h b c
  exact ⟨f a, (s _ _).mp k⟩
theorem homogeneous_and_not_anti_reflexive_imp_reflexive : Homogeneous R → ¬ AntiReflexive R → Reflexive R :=
  fun h n c => by
    simp only [AntiReflexive, not_forall, not_not] at n
    obtain ⟨a, k⟩ := n
    obtain ⟨f, g, ⟨_, _, s⟩, rfl⟩ := h a c
    exact (s _ _).mp k
theorem homogeneous_and_rigid_imp_coreflexive : Homogeneous R → Rigid R → Coreflexive R := fun h r a b _ => by
  obtain ⟨f, g, s, rfl⟩ := h a b
  exact (r f g s a).symm
theorem well_order_imp_rigid : WellOrder R → Rigid R := fun ⟨⟨⟨_, anti⟩, total⟩, least⟩ f g ⟨gf, fg, s⟩ a => by
  apply Classical.byContradiction; intro n
  -- the first one that moves
  obtain ⟨m, k, l⟩ := least (fun x => f x ≠ x) ⟨a, n⟩
  have one {x y} (h : f x = f y) : x = y := by rw [← gf x, h, gf]
  rcases total m (f m) with h | h
  · have u : f (g m) ≠ g m := fun e => k (by rw [fg] at e; rw [e, fg, ← e])
    have v : R (g m) m := by rw [s, fg]; exact h
    have := anti _ _ (l _ u) v
    exact k (by nth_rw 1 [this]; exact fg m)
  · exact k (one (Classical.byContradiction fun u => k (anti _ _ h (l _ u))))

/-! ### When the element is the only one

For the `only_when` of `data/properties.toml`: when two elements do what the property says of one, they are
the same. -/

theorem anti_symmetric_imp_only_has_least {S : Type u} {x : S → S → Prop} (h : AntiSymmetric x) :
    ∀ m n, (∀ a, x m a) → (∀ a, x n a) → m = n := fun m n p q => h m n (p n) (q m)
theorem anti_symmetric_imp_only_has_greatest {S : Type u} {x : S → S → Prop} (h : AntiSymmetric x) :
    ∀ m n, (∀ a, x a m) → (∀ a, x a n) → m = n := fun m n p q => h m n (q m) (p n)
theorem anti_symmetric_imp_only_has_joins {S : Type u} {x : S → S → Prop} (h : AntiSymmetric x) :
    ∀ a b m n, (x a m ∧ x b m ∧ ∀ v, x a v → x b v → x m v) → (x a n ∧ x b n ∧ ∀ v, x a v → x b v → x n v) →
    m = n := fun _ _ m n p q => h m n (p.2.2 n q.1 q.2.1) (q.2.2 m p.1 p.2.1)
theorem anti_symmetric_imp_only_has_meets {S : Type u} {x : S → S → Prop} (h : AntiSymmetric x) :
    ∀ a b m n, (x m a ∧ x m b ∧ ∀ v, x v a → x v b → x v m) → (x n a ∧ x n b ∧ ∀ v, x v a → x v b → x v n) →
    m = n := fun _ _ m n p q => h m n (q.2.2 m p.1 p.2.1) (p.2.2 n q.1 q.2.1)
theorem right_unique_imp_only_left_total {S : Type u} {x : S → S → Prop} (h : RightUnique x) :
    ∀ a b c, x a b → x a c → b = c := h
theorem left_unique_imp_only_right_total {S : Type u} {x : S → S → Prop} (h : LeftUnique x) :
    ∀ a b c, x b a → x c a → b = c := fun a b c p q => h b a c p q

theorem right_unique_imp_confluent : RightUnique R → Confluent R := fun u a b c h k => by
  have go : ∀ {a b}, Relation.TransGen R a b → ∀ c, Leads R a c → Leads R b c ∨ Leads R c b := fun {a b} h => by
    induction h using Relation.TransGen.head_induction_on with
    | single r =>
        intro c k
        rcases k with rfl | k
        · exact .inr (.inr (.single r))
        · obtain ⟨d, s, t⟩ := Relation.TransGen.head'_iff.mp k
          cases u _ _ _ r s
          exact .inl ((Relation.reflTransGen_iff_eq_or_transGen.mp t).imp Eq.symm id)
    | head r _ ih =>
        intro c k
        rcases k with rfl | k
        · exact .inr (.inr (.head r ‹_›))
        · obtain ⟨d, s, t⟩ := Relation.TransGen.head'_iff.mp k
          cases u _ _ _ r s
          exact ih c ((Relation.reflTransGen_iff_eq_or_transGen.mp t).imp Eq.symm id)
  rcases h with rfl | h
  · exact ⟨c, k, .inl rfl⟩
  · rcases go h c k with l | l
    · exact ⟨c, l, .inl rfl⟩
    · exact ⟨b, .inl rfl, l⟩
theorem complete_imp_confluent : Complete R → Confluent R := fun t a b c _ _ => by
  by_cases e : b = c
  · exact ⟨b, .inl rfl, .inl e.symm⟩
  · rcases t b c e with h | h
    · exact ⟨c, .inr (.single h), .inl rfl⟩
    · exact ⟨b, .inl rfl, .inr (.single h)⟩
theorem asymmetric_and_circular_and_dense_imp_empty : Asymmetric R → Circular R → Endorelation.Dense R → Endorelation.Empty R :=
  fun s c d a b h => (d a b h).elim fun _ k => s _ _ h (c _ _ _ k.1 k.2)
theorem asymmetric_and_transitive_and_circular_and_left_total_imp_empty :
    Asymmetric R → Transitive R → Circular R → LeftTotal R → Endorelation.Empty R := fun s t c l a b h =>
  (l b).elim fun x k => s _ _ (t _ _ _ h k) (c _ _ _ h k)
theorem asymmetric_and_transitive_and_circular_and_right_total_imp_empty :
    Asymmetric R → Transitive R → Circular R → RightTotal R → Endorelation.Empty R := fun s t c l a b h =>
  (l a).elim fun x k => s _ _ (t _ _ _ k h) (c _ _ _ k h)
theorem well_founded_and_dense_imp_empty : Endorelation.WellFounded R → Endorelation.Dense R → Endorelation.Empty R := fun w d a b h => by
  obtain ⟨m, k, n⟩ := w (fun x => R a x) ⟨b, h⟩
  obtain ⟨x, p, q⟩ := d a m k
  exact n x p q
theorem conversely_well_founded_and_dense_imp_empty : ConverselyWellFounded R → Endorelation.Dense R → Endorelation.Empty R := fun w d a b h => by
  obtain ⟨m, k, n⟩ := w (fun x => R x b) ⟨a, h⟩
  obtain ⟨x, p, q⟩ := d m b k
  exact n x q p
theorem well_founded_and_right_total_imp_empty : Endorelation.WellFounded R → RightTotal R → Endorelation.Empty R := fun w t a _ _ => by
  obtain ⟨m, _, n⟩ := w (fun _ => True) ⟨a, trivial⟩
  obtain ⟨x, h⟩ := t m
  exact n x trivial h
theorem conversely_well_founded_and_left_total_imp_empty : ConverselyWellFounded R → LeftTotal R → Endorelation.Empty R := fun w t a _ _ => by
  obtain ⟨m, _, n⟩ := w (fun _ => True) ⟨a, trivial⟩
  obtain ⟨x, h⟩ := t m
  exact n x trivial h
/-- The first element that moves could only go further, and what comes to its place would come from further. -/
theorem well_founded_and_complete_imp_rigid : Endorelation.WellFounded R → Complete R → Rigid R := fun w t f g ⟨p, q, r⟩ a => by
  classical
  by_contra h
  obtain ⟨m, k, n⟩ := w (fun x => f x ≠ x) ⟨a, h⟩
  have still (x : S) (l : R x m) : f x = x := Classical.not_not.mp fun e => n x e l
  rcases t (f m) m k with l | l
  · exact k (by rw [← p (f m), still _ l, p])
  · have b : g m ≠ m := fun e => k (by conv_lhs => rw [← e, q])
    rcases t (g m) m b with l' | l'
    · exact b (by rw [← q m, p, still _ l'] )
    · have l'' := (r _ _).mp l'
      rw [q] at l''
      obtain ⟨u, v, i⟩ := w (fun x => x = m ∨ x = f m) ⟨m, .inl rfl⟩
      rcases v with rfl | rfl
      · exact i _ (.inr rfl) l''
      · exact i _ (.inl rfl) l
theorem conversely_well_founded_and_complete_imp_rigid : ConverselyWellFounded R → Complete R → Rigid R := fun w t f g ⟨p, q, r⟩ =>
  well_founded_and_complete_imp_rigid (fun a b => R b a) w (fun a b n => (t a b n).symm) f g ⟨p, q, fun _ _ => r _ _⟩

/-- When an element is only related to itself, any two of them can be swapped. -/
theorem identity_and_rigid_imp_complete : Identity R → Rigid R → Complete R := fun i r a b n => by
  classical
  refine absurd (r (Equiv.swap a b) (Equiv.swap a b) ⟨Equiv.swap_swap a b |> fun h x => congrFun (congrArg DFunLike.coe h) x,
    Equiv.swap_swap a b |> fun h x => congrFun (congrArg DFunLike.coe h) x, fun x y => ?_⟩ a) ?_
  · rw [i x y, i _ _, (Equiv.swap a b).injective.eq_iff]
  · rw [Equiv.swap_apply_left]; exact n.symm

end rules.endorelation
