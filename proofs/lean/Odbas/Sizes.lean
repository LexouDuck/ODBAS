import Mathlib.Algebra.CharZero.Infinite
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Topology.Instances.AddCircle.Defs
import Odbas.Divisors
import Odbas.Heisenberg
import Odbas.LineFacts
import Odbas.Matrices
import Odbas.Partitions
import Odbas.Prufer
import Odbas.Relations
import Odbas.TableFacts
import Odbas.UnitOctonions

/-! Which structures have endlessly many elements, or at least three. That is all that = and ≠ depend on. -/

namespace Odbas.Sizes
open Relations

/-! ### Parts of the numbers -/

instance : Infinite {x : ℕ // x ≠ 0} := .of_injective (fun n : ℕ => ⟨n + 1, n.succ_ne_zero⟩) fun _ _ h => by
  simpa using h
instance : Infinite {x : ℤ // x ≠ 0} := .of_injective (fun n : ℕ => ⟨n + 1, by omega⟩) fun _ _ h => by simpa using h
section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
instance : Infinite {x : K // 0 < x} := .of_injective (fun n : ℕ => ⟨n + 1, by positivity⟩) fun _ _ h => by simpa using h
instance : Infinite {x : K // 0 ≤ x} := .of_injective (fun n : ℕ => ⟨n + 1, by positivity⟩) fun _ _ h => by simpa using h
end
instance {K : Type*} [Field K] [CharZero K] : Infinite Kˣ :=
  .of_injective (fun n : ℕ => Units.mk0 (n + 1 : K) (by exact_mod_cast n.succ_ne_zero)) fun _ _ h => by
    simpa using congrArg Units.val h
theorem part (n : ℕ) : 0 ≤ (1 : ℝ) / (n + 1) ∧ (1 : ℝ) / (n + 1) ≤ 1 :=
  ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]⟩
theorem part_injective {m n : ℕ} (h : (1 : ℝ) / (m + 1) = 1 / (n + 1)) : m = n := by
  rw [one_div, one_div, inv_inj] at h; simpa using h
instance : Infinite {x : ℝ // 0 ≤ x ∧ x ≤ 1} := .of_injective (fun n : ℕ => ⟨_, part n⟩) fun _ _ h =>
  part_injective (congrArg Subtype.val h)
instance : Infinite {x : ℝ // -1 ≤ x ∧ x ≤ 1} :=
  .of_injective (fun n : ℕ => ⟨_, by linarith [part n], (part n).2⟩) fun _ _ h => part_injective (congrArg Subtype.val h)
instance : Infinite {x : ℝ // -1 < x ∧ x < 1} :=
  .of_injective (fun n : ℕ => ⟨1 / (n + 1) / 2, by linarith [part n], by linarith [(part n).2]⟩) fun _ _ h =>
    part_injective ((div_left_inj' two_ne_zero).mp (congrArg Subtype.val h))
instance {A : Type*} [Hypercomplex A] : Infinite {x : A // x ≠ 0} :=
  .of_injective (fun n : ℕ => ⟨((n + 1 : ℕ) : ℝ) • 1, fun h => by
    rw [← zero_smul ℝ (1 : A)] at h; exact n.succ_ne_zero (by exact_mod_cast Hypercomplex.real_injective h)⟩) fun _ _ h => by
    have := Hypercomplex.real_injective (congrArg Subtype.val h); simpa using this
instance (p : ℕ) [Fact p.Prime] : Infinite (PadicInt p) := .of_injective (Nat.cast : ℕ → PadicInt p) Nat.cast_injective

/-! ### Points of a circle -/

/-- The point of the circle of size 1 on the line from (−1, 0) with the slope n. -/
noncomputable def c (n : ℕ) : ℝ := 2 / (1 + n ^ 2) - 1
noncomputable def s (n : ℕ) : ℝ := 2 * n / (1 + n ^ 2)
theorem on_circle (n : ℕ) : c n * c n + s n * s n = 1 := by
  have : (1 + n ^ 2 : ℝ) ≠ 0 := by positivity
  unfold c s; field_simp; ring
theorem c_injective {m n : ℕ} (h : c m = c n) : m = n := by
  have h : (2 : ℝ) / (1 + m ^ 2) = 2 / (1 + n ^ 2) := by unfold c at h; linarith
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have : (n : ℝ) ^ 2 = m ^ 2 := by linarith
  exact (Nat.pow_left_injective (show 2 ≠ 0 by decide) (by exact_mod_cast this)).symm
theorem s_nonneg (n : ℕ) : 0 ≤ s n := by unfold s; positivity

instance (κ : ℝ) : Infinite (Line κ) := .of_injective (fun n : ℕ => Lines.flat (c n) (s n) (on_circle n)) fun _ _ h =>
  c_injective (congrArg Line.x h)
instance (κ : ℝ) : Infinite (Undirected κ) :=
  .of_injective (fun n : ℕ => Quot.mk _ (Lines.flat (c n) (s n) (on_circle n))) fun m n h => by
    rcases Lines.same_or_reverse _ _ h with h | h
    · exact c_injective (congrArg Line.x h)
    · have y : s m = -s n := congrArg Line.y h
      have zero {n : ℕ} (h : s n = 0) : n = 0 := by
        unfold s at h
        rw [div_eq_zero_iff] at h
        rcases h with h | h
        · simpa using h
        · have : (0 : ℝ) < 1 + n ^ 2 := by positivity
          exact absurd h this.ne'
      rw [zero (n := m) (by linarith [s_nonneg m, s_nonneg n]), zero (n := n) (by linarith [s_nonneg m, s_nonneg n])]
instance : Infinite UnitOctonion :=
  .of_injective (fun n : ℕ => ⟨(⟨⟨c n, s n, 0, 0⟩, 0⟩ : Octonion), by
    show Quaternion.normSq _ + Quaternion.normSq _ = (1 : ℝ)
    simp only [Quaternion.normSq_def']; have := on_circle n; simp; linarith⟩) fun _ _ h =>
    c_injective (congrArg (fun a : UnitOctonion => a.1.fst.re) h)

/-! ### Groups -/

instance : Infinite (AddCircle (2 * Real.pi)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have : Infinite (Set.Ico (0 : ℝ) (0 + 2 * Real.pi)) := Set.Ico.infinite (by linarith [Real.pi_pos])
  exact .of_injective _ (AddCircle.equivIco (2 * Real.pi) 0).symm.injective
instance : Infinite Heisenberg := .of_injective (fun x : ℝ => ⟨x, 0, 0⟩) fun _ _ h => congrArg Heisenberg.x h
/-- For each k, there is a point that is back to 1 after pᵏ turns, and not before. -/
instance (p : ℕ) [Fact p.Prime] : Infinite (Prufer p) := by
  have r (k : ℕ) := Complex.isPrimitiveRoot_exp (p ^ k) (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
  refine .of_injective (fun k : ℕ => (⟨Units.mk0 _ (Complex.exp_ne_zero (2 * Real.pi * Complex.I / (p ^ k : ℕ))),
    k, Units.ext (r k).pow_eq_one⟩ : Prufer p)) fun i j h => ?_
  have h : Complex.exp (2 * Real.pi * Complex.I / (p ^ i : ℕ)) = Complex.exp (2 * Real.pi * Complex.I / (p ^ j : ℕ)) :=
    congrArg (fun a : Prufer p => (a.1 : ℂ)) h
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le ((r i).unique (h ▸ r j))
instance (m n : ℕ) [NeZero m] [NeZero n] : Infinite (Matrix (Fin m) (Fin n) ℝ) :=
  inferInstanceAs (Infinite (Fin m → Fin n → ℝ))
instance (n : ℕ) [NeZero n] : Infinite (Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  .of_injective (fun x : ℝˣ => Units.map ((Matrix.scalar (Fin n) : ℝ →+* _) : ℝ →* Matrix (Fin n) (Fin n) ℝ) x) fun x y h =>
    Units.ext (Matrix.scalar_inj.mp (show Matrix.scalar (Fin n) (x : ℝ) = Matrix.scalar (Fin n) (y : ℝ) from congrArg Units.val h))

theorem three_of_card (S : Type*) [Fintype S] (h : 2 < Fintype.card S) : Three S := ⟨Fintype.two_lt_card_iff.mp h⟩
instance (n : ℕ) [Fact (2 ≤ n)] : NeZero n := ⟨by have := Fact.out (p := 2 ≤ n); omega⟩
instance (n : ℕ) [Fact (2 ≤ n)] : Three (QuaternionGroup n) := three_of_card _ (by
  have := Fact.out (p := 2 ≤ n); rw [QuaternionGroup.card]; omega)
theorem alternating (n : ℕ) [Fact (2 ≤ n)] :
    Subsingleton (alternatingGroup (Fin n)) ∨ Three (alternatingGroup (Fin n)) := by
  have l := Fact.out (p := 2 ≤ n)
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr l
  have card : 2 * Fintype.card (alternatingGroup (Fin n)) = n.factorial := by
    rw [two_mul_card_alternatingGroup, Fintype.card_perm, Fintype.card_fin]
  rcases l.eq_or_lt with rfl | l
  · exact .inl (Fintype.card_le_one_iff_subsingleton.mp (by have : Nat.factorial 2 = 2 := rfl; omega))
  · have : Nat.factorial 3 ≤ n.factorial := Nat.factorial_le l
    have : Nat.factorial 3 = 6 := rfl
    exact .inr (three_of_card _ (by omega))
instance (n : ℕ) [NeZero n] : Finite (Divisors n) := by
  refine Finite.of_injective (β := Fin (n + 1)) (fun d => ⟨d.1, Nat.lt_succ_of_le (Nat.le_of_dvd (NeZero.pos n) d.2)⟩) ?_
  exact fun a b h => Divisors.ext (congrArg Fin.val h)

/-! ### Rotations -/

section
open Matrix
/-- −1 for the i-th coordinate. -/
def flip {n : ℕ} (i k : Fin n) : ℝ := if k = i then -1 else 1
/-- Half a turn, in the plane of the coordinates i and j. -/
def half {n : ℕ} (i j : Fin n) : specialOrthogonalGroup (Fin n) ℝ := ⟨diagonal fun k => flip i k * flip j k, by
  have sq (i k : Fin n) : flip i k * flip i k = 1 := by unfold flip; split <;> norm_num
  refine mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff _ _).mpr ?_, ?_⟩
  · rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext k
    show flip i k * flip j k * (flip i k * flip j k) = 1
    rw [mul_mul_mul_comm, sq, sq, one_mul]
  · rw [det_diagonal, Finset.prod_mul_distrib]; simp [flip]⟩
theorem half_apply {n : ℕ} (i j k : Fin n) : (half i j).1 k k = flip i k * flip j k := diagonal_apply_eq _ k
noncomputable def turn (n : ℕ) : specialOrthogonalGroup (Fin 2) ℝ := ⟨!![c n, -s n; s n, c n],
  mem_specialOrthogonalGroup_fin_two_iff.mpr ⟨rfl, by simp, by have := on_circle n; simp; linarith⟩⟩
instance : Infinite (specialOrthogonalGroup (Fin 2) ℝ) := .of_injective turn fun _ _ h =>
  c_injective (congrArg (fun a : specialOrthogonalGroup (Fin 2) ℝ => a.1 0 0) h)
instance : Subsingleton (specialOrthogonalGroup (Fin 1) ℝ) := ⟨fun a b => by
  have one (a : specialOrthogonalGroup (Fin 1) ℝ) : (a.1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 :=
    (det_fin_one a.1).symm.trans (mem_specialOrthogonalGroup_iff.mp a.2).2
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, one, one]⟩
theorem rotations (n : ℕ) [NeZero n] : Subsingleton (specialOrthogonalGroup (Fin n) ℝ) ∨ Three (specialOrthogonalGroup (Fin n) ℝ) := by
  match n, ‹NeZero n› with
  | 1, _ => exact .inl inferInstance
  | 2, _ => exact .inr inferInstance
  | n + 3, _ =>
    -- half turns in the planes of the first coordinate and of one of the two after it, and in no plane
    have at_ (i k : Fin (n + 3)) (n0 : k ≠ 0) : (half 0 i).1 k k = if k = i then -1 else 1 := by
      rw [half_apply, flip, flip, ite_eq_right n0, one_mul]
    have d1 : (1 : Fin (n + 3)) ≠ 0 := by simp [Fin.ext_iff]
    have d2 : (2 : Fin (n + 3)) ≠ 0 := by simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < n + 3 by omega)]
    have d3 : (1 : Fin (n + 3)) ≠ 2 := by
      simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < n + 3 by omega), Nat.mod_eq_of_lt (show 1 < n + 3 by omega)]
    refine .inr ⟨half 0 0, half 0 1, half 0 2, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := congrArg (fun a => a.1 (1 : Fin (n + 3)) 1) h
      simp only [at_ _ _ d1, ite_true, d1, ite_false] at this; norm_num at this
    · have := congrArg (fun a => a.1 (2 : Fin (n + 3)) 2) h
      simp only [at_ _ _ d2, ite_true, d2, ite_false] at this; norm_num at this
    · have := congrArg (fun a => a.1 (1 : Fin (n + 3)) 1) h
      simp only [at_ _ _ d1, ite_true, d3, ite_false] at this; norm_num at this
end

/-! ### Sets and tables -/

/-- Otherwise there would be a set of all the sets, which would be in itself. -/
instance : Infinite ZFSet.{0} := by
  by_contra f
  have : Finite ZFSet.{0} := not_infinite_iff_finite.mp f
  have : Small.{0} ZFSet.{0} := inferInstance
  exact ZFSet.mem_irrefl (ZFSet.range (id : ZFSet.{0} → ZFSet.{0})) (ZFSet.mem_range.mpr ⟨_, rfl⟩)
instance : Infinite Table := .of_injective (fun n : ℕ => Table.blank {n}) fun _ _ h => by
  simpa [Table.blank] using congrArg Table.columns h
instance : Infinite (Setoid ℕ) := .of_injective Partitions.with_zero fun _ _ h => Partitions.with_zero_le h.le

end Odbas.Sizes
