import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Endorelation

/-! The lines of the Euclidean, elliptic and hyperbolic planes, all three at once.

A line with a direction is given by the numbers (x, y, z) that are perpendicular to it, chosen such
that x² + y² + κz² = 1, where κ is the curvature of the plane:

- κ = 0, Euclidean: the points (p, q) such that xp + yq = z. Here (x, y) is a direction at a right
  angle to the line, and z is how far it is from the origin.
- κ = 1, elliptic: the points (p, q, r) of the sphere such that xp + yq + zr = 0.
- κ = −1, hyperbolic: the points (p, q, r) of the hyperboloid r² = 1 + p² + q² such that
  xp + yq = zr.

(−x, −y, −z) is the same line in the other direction. The product a·b = xx' + yy' + κzz' of two
lines tells everything about how they lie:

- when it is between −1 and 1, they meet, and it is the cosine of the angle between them;
- when it is 1 or −1, they are parallel or the same (limiting parallel, in the hyperbolic plane);
- beyond that, which is only possible when κ = −1, they are ultraparallel. -/

namespace Odbas
open Endorelation

/-- A line with a direction, in the plane of curvature `κ`. -/
@[ext] structure Line (κ : ℝ) where
  x : ℝ
  y : ℝ
  z : ℝ
  unit : x * x + y * y + κ * (z * z) = 1

namespace Line
variable {κ : ℝ}

def dot (a b : Line κ) : ℝ := a.x * b.x + a.y * b.y + κ * (a.z * b.z)

/-- The same line in the other direction. -/
def reverse (a : Line κ) : Line κ := ⟨-a.x, -a.y, -a.z, by linear_combination a.unit⟩

theorem dot_self (a : Line κ) : a.dot a = 1 := a.unit
theorem dot_comm (a b : Line κ) : a.dot b = b.dot a := by simp only [dot]; ring
theorem reverse_reverse (a : Line κ) : a.reverse.reverse = a := by simp [reverse]
theorem reverse_dot (a b : Line κ) : a.reverse.dot b = -a.dot b := by simp only [dot, reverse]; ring
theorem dot_reverse (a b : Line κ) : a.dot b.reverse = -a.dot b := by simp only [dot, reverse]; ring

/-! ### Relations, defined by the product -/

def Perpendicular (a b : Line κ) : Prop := a.dot b = 0
def Oblique (a b : Line κ) : Prop := a.dot b ≠ 0 ∧ a.dot b * a.dot b < 1
def Acute (a b : Line κ) : Prop := 0 < a.dot b ∧ a.dot b < 1
def Obtuse (a b : Line κ) : Prop := a.dot b < 0 ∧ -1 < a.dot b
/-- They do not meet, or are the same. When κ = −1: they are limiting parallel, or the same. -/
def Parallel (a b : Line κ) : Prop := a.dot b * a.dot b = 1
def NotParallel (a b : Line κ) : Prop := ¬ Parallel a b
def Ultraparallel (a b : Line κ) : Prop := 1 < a.dot b * a.dot b
def NotUltraparallel (a b : Line κ) : Prop := ¬ Ultraparallel a b

end Line

/-! ### Lines without a direction -/

/-- A line and the same in the other direction are made one. -/
def Undirected (κ : ℝ) : Type :=
  Quot fun a b : Line κ => b = a.reverse

/-- A relation between lines, whatever their directions. -/
def Undirected.rel {κ : ℝ} (R : Line κ → Line κ → Prop) (a b : Undirected κ) : Prop :=
  ∃ u v, Quot.mk _ u = a ∧ Quot.mk _ v = b ∧ R u v

namespace Lines
open Line
variable {κ : ℝ}

/-- `S` is made of the lines, with or without a direction, and `R'` is `R` on them. What follows is
proved once for both. -/
structure Model {S : Type} (R' : S → S → Prop) (R : Line κ → Line κ → Prop) where
  of : Line κ → S
  all : ∀ s, ∃ a, of a = s
  rel : ∀ a b, R' (of a) (of b) ↔ R a b
  same : ∀ a b, of a = of b → a = b ∨ a = b.reverse
  comm : ∀ a b, R a b → R b a

theorem same_or_reverse (a b : Line κ)
    (h : (Quot.mk _ a : Undirected κ) = Quot.mk _ b) : a = b ∨ a = b.reverse := by
  have e := Quot.eqvGen_exact h
  clear h
  induction e with
  | rel a b h => subst h; exact .inr (reverse_reverse a).symm
  | refl a => exact .inl rfl
  | symm a b _ ih =>
    rcases ih with h | h
    · exact .inl h.symm
    · subst h; exact .inr (reverse_reverse b).symm
  | trans a b c _ _ ih1 ih2 =>
    rcases ih1 with h | h <;> rcases ih2 with g | g <;>
      subst h <;> subst g
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr rfl
    · exact .inl (reverse_reverse c)

def directed {R : Line κ → Line κ → Prop} (comm : ∀ a b, R a b → R b a) : Model R R where
  of a := a
  all s := ⟨s, rfl⟩
  rel _ _ := Iff.rfl
  same _ _ h := .inl h
  comm := comm

/-- For a relation that does not depend on the directions. -/
def undirected {R : Line κ → Line κ → Prop} (comm : ∀ a b, R a b → R b a)
    (flip : ∀ a b, R a b → R a.reverse b) : Model (Undirected.rel R) R where
  of a := Quot.mk _ a
  all := Quot.exists_rep
  rel a b := by
    constructor
    · rintro ⟨u, v, hu, hv, h⟩
      have h' : R a v := by
        rcases same_or_reverse u a hu with e | e
        · exact e ▸ h
        · have := flip u v h; rwa [e, reverse_reverse] at this
      rcases same_or_reverse v b hv with e | e
      · exact e ▸ h'
      · have := flip v a (comm a v h'); rw [e, reverse_reverse] at this; exact comm b a this
    · exact fun h => ⟨a, b, rfl, rfl, h⟩
  same := same_or_reverse
  comm := comm

theorem perp_comm (a b : Line κ) (h : Perpendicular a b) : Perpendicular b a := by
  rwa [Perpendicular, dot_comm]
theorem oblique_comm (a b : Line κ) (h : Oblique a b) : Oblique b a := by
  rwa [Oblique, dot_comm]
theorem acute_comm (a b : Line κ) (h : Acute a b) : Acute b a := by rwa [Acute, dot_comm]
theorem obtuse_comm (a b : Line κ) (h : Obtuse a b) : Obtuse b a := by rwa [Obtuse, dot_comm]
theorem par_comm (a b : Line κ) (h : Parallel a b) : Parallel b a := by rwa [Parallel, dot_comm]
theorem npar_comm (a b : Line κ) (h : NotParallel a b) : NotParallel b a :=
  fun g => h (par_comm b a g)
theorem ultra_comm (a b : Line κ) (h : Ultraparallel a b) : Ultraparallel b a := by
  rwa [Ultraparallel, dot_comm]
theorem nultra_comm (a b : Line κ) (h : NotUltraparallel a b) : NotUltraparallel b a :=
  fun g => h (ultra_comm b a g)

theorem perp_reverse (a b : Line κ) (h : Perpendicular a b) : Perpendicular a.reverse b := by
  rw [Perpendicular] at *; rw [reverse_dot, h, neg_zero]
theorem oblique_reverse (a b : Line κ) (h : Oblique a b) : Oblique a.reverse b := by
  rw [Oblique] at *; rw [reverse_dot]; exact ⟨neg_ne_zero.mpr h.1, by linarith [h.2]⟩
theorem par_reverse (a b : Line κ) (h : Parallel a b) : Parallel a.reverse b := by
  rw [Parallel] at *; rw [reverse_dot]; linarith
theorem npar_reverse (a b : Line κ) (h : NotParallel a b) : NotParallel a.reverse b :=
  fun g => h (by have := par_reverse a.reverse b g; rwa [reverse_reverse] at this)
theorem ultra_reverse (a b : Line κ) (h : Ultraparallel a b) : Ultraparallel a.reverse b := by
  rw [Ultraparallel] at *; rw [reverse_dot]; linarith
theorem nultra_reverse (a b : Line κ) (h : NotUltraparallel a b) : NotUltraparallel a.reverse b :=
  fun g => h (by have := ultra_reverse a.reverse b g; rwa [reverse_reverse] at this)

/-! ### From lines to `S` -/

section
variable {S : Type} {R' : S → S → Prop} {R : Line κ → Line κ → Prop} (m : Model R' R)
include m

theorem symmetric : Endorelation.Symmetric R' := fun s t => by
  obtain ⟨a, rfl⟩ := m.all s; obtain ⟨b, rfl⟩ := m.all t
  rw [m.rel, m.rel]; exact m.comm a b
theorem reflexive (h : ∀ a, R a a) : Reflexive R' := fun s => by
  obtain ⟨a, rfl⟩ := m.all s; exact (m.rel a a).mpr (h a)
theorem antiReflexive (h : ∀ a, ¬ R a a) : AntiReflexive R' := fun s => by
  obtain ⟨a, rfl⟩ := m.all s; exact fun g => h a ((m.rel a a).mp g)
theorem transitive (h : ∀ a b c, R a b → R b c → R a c) : Transitive R' := fun s t u => by
  obtain ⟨a, rfl⟩ := m.all s; obtain ⟨b, rfl⟩ := m.all t; obtain ⟨c, rfl⟩ := m.all u
  simp only [m.rel]; exact h a b c
theorem antiTransitive (h : ∀ a b c, R a b → R b c → ¬ R a c) : AntiTransitive R' :=
  fun s t u => by
    obtain ⟨a, rfl⟩ := m.all s; obtain ⟨b, rfl⟩ := m.all t; obtain ⟨c, rfl⟩ := m.all u
    simp only [m.rel]; exact h a b c
theorem cotransitive (h : ∀ a b c, ¬ R a b → ¬ R b c → ¬ R a c) : Cotransitive R' :=
  fun s t u => by
    obtain ⟨a, rfl⟩ := m.all s; obtain ⟨b, rfl⟩ := m.all t; obtain ⟨c, rfl⟩ := m.all u
    simp only [m.rel]
    intro ac
    by_cases ab : R a b
    · exact .inl ab
    · exact .inr (Classical.byContradiction fun bc => h a b c ab bc ac)
theorem transitivityOfIncomparability (h : ∀ a b c, ¬ R a b → ¬ R b c → ¬ R a c) :
    TransitivityOfIncomparability R' := fun s t u => by
  obtain ⟨a, rfl⟩ := m.all s; obtain ⟨b, rfl⟩ := m.all t; obtain ⟨c, rfl⟩ := m.all u
  simp only [m.rel]
  exact fun x y => ⟨h a b c x.1 y.1, fun ca => h a b c x.1 y.1 (m.comm c a ca)⟩
theorem difunctional (h : ∀ a b c d, R a b → R c b → R c d → R a d) : Difunctional R' :=
  fun s t u v => by
    obtain ⟨a, rfl⟩ := m.all s; obtain ⟨b, rfl⟩ := m.all t
    obtain ⟨c, rfl⟩ := m.all u; obtain ⟨d, rfl⟩ := m.all v
    simp only [m.rel]; exact h a b c d
theorem not_difunctional (a b c d : Line κ) (ab : R a b) (cb : R c b) (cd : R c d) (ad : ¬ R a d) :
    ¬ Difunctional R' := fun g =>
  ad ((m.rel a d).mp (g _ _ _ _ ((m.rel a b).mpr ab) ((m.rel c b).mpr cb) ((m.rel c d).mpr cd)))
theorem leftTotal (h : ∀ a, ∃ x, R a x) : LeftTotal R' := fun s => by
  obtain ⟨a, rfl⟩ := m.all s; obtain ⟨x, hx⟩ := h a; exact ⟨m.of x, (m.rel a x).mpr hx⟩
theorem dense (h : ∀ a b, R a b → ∃ x, R a x ∧ R x b) : Dense R' := fun s t g => by
  obtain ⟨a, rfl⟩ := m.all s; obtain ⟨b, rfl⟩ := m.all t
  obtain ⟨x, h1, h2⟩ := h a b ((m.rel a b).mp g)
  exact ⟨m.of x, (m.rel a x).mpr h1, (m.rel x b).mpr h2⟩
theorem downwardDirected (h : ∀ a b, ∃ x, R x a ∧ R x b) : DownwardDirected R' := fun s t => by
  obtain ⟨a, rfl⟩ := m.all s; obtain ⟨b, rfl⟩ := m.all t
  obtain ⟨x, h1, h2⟩ := h a b
  exact ⟨m.of x, (m.rel x a).mpr h1, (m.rel x b).mpr h2⟩

/-! What is related to itself nowhere. -/

theorem not_leftQuasiReflexive (h : ∀ a, ¬ R a a) (a b : Line κ) (ab : R a b) :
    ¬ LeftQuasiReflexive R' :=
  fun g => h a ((m.rel a a).mp (g _ _ ((m.rel a b).mpr ab)))
theorem not_hasIncreasingPair (h : ∀ a, ¬ R a a) (a : Line κ) : ¬ HasIncreasingPair R' :=
  fun g => by obtain ⟨_, _, _, r⟩ := g fun _ => m.of a; exact h a ((m.rel a a).mp r)
theorem not_hasLeast (h : ∀ a, ∃ b, ¬ R a b) : ¬ HasLeast R' := fun ⟨s, g⟩ => by
  obtain ⟨a, rfl⟩ := m.all s; obtain ⟨b, ab⟩ := h a; exact ab ((m.rel a b).mp (g _))
theorem not_hasGreatest (h : ∀ a, ∃ b, ¬ R a b) : ¬ HasGreatest R' := fun ⟨s, g⟩ => by
  obtain ⟨a, rfl⟩ := m.all s; obtain ⟨b, ab⟩ := h a
  exact ab (m.comm b a ((m.rel b a).mp (g _)))

/-! What is related to itself everywhere. -/

theorem not_antiAsymmetric (h : ∀ a, R a a) (a : Line κ) : ¬ AntiAsymmetric R' :=
  fun g => g _ _ ((m.rel a a).mpr (h a)) ((m.rel a a).mpr (h a)) rfl
theorem not_antiTransitive_of_refl (h : ∀ a, R a a) (a : Line κ) : ¬ AntiTransitive R' :=
  fun g => g _ _ _ ((m.rel a a).mpr (h a)) ((m.rel a a).mpr (h a)) ((m.rel a a).mpr (h a))

/-! What a few lines refute. -/

theorem not_coreflexive (a b : Line κ) (ab : R a b) (n : a ≠ b) (n' : a ≠ b.reverse) :
    ¬ Coreflexive R' := fun g => (m.same a b (g _ _ ((m.rel a b).mpr ab))).elim n n'
theorem not_complete (a b : Line κ) (ab : ¬ R a b) (n : a ≠ b) (n' : a ≠ b.reverse) :
    ¬ Complete R' := fun g => (g (m.of a) (m.of b) fun e => (m.same a b e).elim n n').elim
  (fun r => ab ((m.rel a b).mp r)) (fun r => ab (m.comm b a ((m.rel b a).mp r)))
theorem not_antiIdentity (a b : Line κ) (ab : ¬ R a b) (n : a ≠ b) (n' : a ≠ b.reverse) :
    ¬ AntiIdentity R' :=
  fun g => ab ((m.rel a b).mp ((g _ _).mpr fun e => (m.same a b e).elim n n'))
theorem not_transitive (a b c : Line κ) (ab : R a b) (bc : R b c) (ac : ¬ R a c) :
    ¬ Transitive R' :=
  fun g => ac ((m.rel a c).mp (g _ _ _ ((m.rel a b).mpr ab) ((m.rel b c).mpr bc)))
theorem not_antiTransitive (a b c : Line κ) (ab : R a b) (bc : R b c) (ac : R a c) :
    ¬ AntiTransitive R' :=
  fun g => g _ _ _ ((m.rel a b).mpr ab) ((m.rel b c).mpr bc) ((m.rel a c).mpr ac)
theorem not_cotransitive (a b c : Line κ) (ab : ¬ R a b) (bc : ¬ R b c) (ac : R a c) :
    ¬ Cotransitive R' := fun g => (g _ (m.of b) _ ((m.rel a c).mpr ac)).elim
  (fun r => ab ((m.rel a b).mp r)) (fun r => bc ((m.rel b c).mp r))
theorem not_transitivityOfIncomparability (a b c : Line κ) (ab : ¬ R a b) (bc : ¬ R b c)
    (ac : R a c) : ¬ TransitivityOfIncomparability R' := fun g =>
  (g (m.of a) (m.of b) (m.of c)
    ⟨fun r => ab ((m.rel a b).mp r), fun r => ab (m.comm b a ((m.rel b a).mp r))⟩
    ⟨fun r => bc ((m.rel b c).mp r), fun r => bc (m.comm c b ((m.rel c b).mp r))⟩).1
    ((m.rel a c).mpr ac)
theorem not_leftUnique (a b c : Line κ) (ab : R a b) (cb : R c b) (n : a ≠ c)
    (n' : a ≠ c.reverse) : ¬ LeftUnique R' := fun g =>
  (m.same a c (g _ _ _ ((m.rel a b).mpr ab) ((m.rel c b).mpr cb))).elim n n'
theorem not_ferrers (a b c d : Line κ) (ab : R a b) (cd : R c d) (ad : ¬ R a d) (cb : ¬ R c b) :
    ¬ Ferrers R' := fun g => (g _ _ _ _ ((m.rel a b).mpr ab) ((m.rel c d).mpr cd)).elim
  (fun r => ad ((m.rel a d).mp r)) (fun r => cb ((m.rel c b).mp r))
theorem not_semitransitive (a b c d : Line κ) (ab : R a b) (bc : R b c) (ad : ¬ R a d)
    (dc : ¬ R d c) : ¬ Semitransitive R' := fun g =>
  (g _ _ _ (m.of d) ((m.rel a b).mpr ab) ((m.rel b c).mpr bc)).elim
    (fun r => ad ((m.rel a d).mp r)) (fun r => dc ((m.rel d c).mp r))
theorem not_dense (a b : Line κ) (ab : R a b) (h : ∀ x, R a x → R x b → False) : ¬ Dense R' :=
  fun g => by
    obtain ⟨s, h1, h2⟩ := g _ _ ((m.rel a b).mpr ab)
    obtain ⟨x, rfl⟩ := m.all s
    exact h x ((m.rel a x).mp h1) ((m.rel x b).mp h2)
theorem not_downwardDirected (a b : Line κ) (h : ∀ x, R x a → R x b → False) :
    ¬ DownwardDirected R' := fun g => by
  obtain ⟨s, h1, h2⟩ := g (m.of a) (m.of b)
  obtain ⟨x, rfl⟩ := m.all s
  exact h x ((m.rel x a).mp h1) ((m.rel x b).mp h2)
theorem not_hasIncreasingPair_of (f : ℕ → Line κ) (h : ∀ i j, i < j → ¬ R (f i) (f j)) :
    ¬ HasIncreasingPair R' := fun g => by
  obtain ⟨i, j, ij, r⟩ := g fun n => m.of (f n)
  exact h i j ij ((m.rel _ _).mp r)

end
end Lines
end Odbas
