import Odbas.Pair

/-! The rules of `data/rules.toml` for the `pair` kind. -/

namespace rules.pair
open Odbas Odbas.Pair
variable {S : Type u} (add mul : S → S → S)

theorem second_commutative_and_left_distributive_imp_right_distributive :
    Binary.Commutative mul → LeftDistributive add mul → RightDistributive add mul := by
  grind

theorem second_commutative_and_right_distributive_imp_left_distributive :
    Binary.Commutative mul → RightDistributive add mul → LeftDistributive add mul := by
  grind

/-- What the rules about neutral elements share: there is only one. -/
private theorem unital_of {op : S → S → S} {e : S} (n : Binary.Neutral op e) : Binary.Unital op :=
  ⟨e, n, fun y h => by rw [← (n y).2, (h e).1]⟩

theorem non_trivial_imp_first_unital :
    NonTrivial add mul → Binary.Unital add := fun ⟨_, _, n, _⟩ => unital_of n
theorem non_trivial_imp_second_unital :
    NonTrivial add mul → Binary.Unital mul := fun ⟨_, _, _, n, _⟩ => unital_of n
theorem no_zero_divisors_imp_first_unital :
    NoZeroDivisors add mul → Binary.Unital add := fun ⟨_, n, _⟩ => unital_of n
theorem complemented_imp_first_unital :
    Complemented add mul → Binary.Unital add := fun ⟨_, _, n, _⟩ => unital_of n
theorem complemented_imp_second_unital :
    Complemented add mul → Binary.Unital mul := fun ⟨_, _, _, n, _⟩ => unital_of n

theorem non_zero_inversible_imp_non_trivial :
    NonZeroInversible add mul → NonTrivial add mul := fun ⟨z, e, h, hz, he, _⟩ =>
  ⟨z, e, fun a => (hz a).symm, fun a => (he a).symm, h.symm⟩

theorem second_associative_and_annihilating_and_non_zero_inversible_imp_no_zero_divisors :
    Binary.Associative mul → Annihilating add mul → NonZeroInversible add mul →
      NoZeroDivisors add mul := by
  intro s ⟨y, hy⟩ ⟨z, e, _, hz, he, inv⟩
  have : y = z := by rw [← (hz y).1, (hy z).1.2]
  subst this
  refine ⟨y, fun a => (hz a).symm, fun a b h => ?_⟩
  by_cases a0 : a = y
  · exact .inl a0
  · have ⟨c, _, hc⟩ := inv a a0
    exact .inr (by rw [← (he b).1, ← hc, s, h, (hy c).2.2])

theorem anticommutative_imp_first_unital :
    Anticommutative add mul → Binary.Unital add :=
  fun ⟨_, n, _⟩ => unital_of n

theorem annihilating_imp_second_absorbant :
    Annihilating add mul → Binary.Absorbant mul :=
  fun ⟨z, h⟩ => ⟨z, fun a => ⟨(h a).2.2, (h a).2.1⟩⟩
theorem non_zero_inversible_imp_first_unital :
    NonZeroInversible add mul → Binary.Unital add :=
  fun ⟨z, _, _, n, _⟩ => ⟨z, fun a => ⟨(n a).2, (n a).1⟩, fun y h => by rw [← (n y).1, (h z).1]⟩
theorem non_zero_inversible_imp_second_unital :
    NonZeroInversible add mul → Binary.Unital mul :=
  fun ⟨_, e, _, _, n, _⟩ => ⟨e, fun a => ⟨(n a).2, (n a).1⟩, fun y h => by rw [← (n y).1, (h e).1]⟩

theorem absorptive_imp_first_idempotent :
    Absorptive add mul → Binary.Idempotent add := by
  intro h a
  have h1 := (h a (add a a)).1
  rwa [(h a a).2] at h1

theorem absorptive_imp_second_idempotent :
    Absorptive add mul → Binary.Idempotent mul := by
  intro h a
  have h1 := (h a (mul a a)).2
  rwa [(h a a).1] at h1

theorem left_distributive_and_second_associative_and_second_idempotent_imp_modular :
    LeftDistributive add mul → Binary.Associative mul → Binary.Idempotent mul → Modular add mul := by
  grind

/-! ### When the element is the only one

For the `only_when` of `data/properties.toml`: when two elements do what the property says of one, they are
the same. -/

theorem only_annihilating : ∀ y z, (∀ a, (add y a = a ∧ add a y = a) ∧ mul y a = y ∧ mul a y = y) →
    (∀ a, (add z a = a ∧ add a z = a) ∧ mul z a = z ∧ mul a z = z) → y = z := fun y z h k =>
  (k y).1.1.symm.trans (h z).1.2
theorem second_associative_imp_only_non_zero_inversible (h : Binary.Associative mul) :
    ∀ z y e f, (z ≠ e ∧ (∀ a, add z a = a ∧ add a z = a) ∧ ∀ a, mul e a = a ∧ mul a e = a) →
    (y ≠ f ∧ (∀ a, add y a = a ∧ add a y = a) ∧ ∀ a, mul f a = a ∧ mul a f = a) →
    ∀ a, a ≠ z → a ≠ y → ∀ b c, (mul a b = e ∧ mul b a = e) → (mul a c = f ∧ mul c a = f) → b = c :=
  fun z y e f n m a _ _ b c p q => by
    obtain rfl : e = f := (m.2.2 e).2.symm.trans (n.2.2 f).1
    rw [← (n.2.2 b).2, ← q.1, ← h, p.2, (n.2.2 c).1]
theorem distributive_lattice_imp_only_complemented (h : DistributiveLattice add mul) :
    ∀ z y e f, (Binary.Neutral add z ∧ Binary.Neutral mul e) → (Binary.Neutral add y ∧ Binary.Neutral mul f) →
    ∀ a b c, (add a b = e ∧ mul a b = z) → (add a c = f ∧ mul a c = y) → b = c :=
  fun z y e f n m a b c p q => by
    obtain rfl : e = f := (m.2 e).1.symm.trans (n.2 f).2
    obtain rfl : z = y := (m.1 z).1.symm.trans (n.1 y).2
    have comm : Binary.Commutative mul := h.1.2.1.2
    have left : LeftDistributive add mul := h.2.1
    have l : mul b c = b := by
      have := left b a c; rw [q.1, (n.2 b).1, comm b a, p.2, (n.1 _).2] at this; exact this.symm
    have r : mul c b = c := by
      have := left c a b; rw [p.1, (n.2 c).1, comm c a, q.2, (n.1 _).2] at this; exact this.symm
    rw [← l, comm, r]

end rules.pair
