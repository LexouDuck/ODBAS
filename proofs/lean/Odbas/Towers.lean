import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Odbas.Groups

/-! Which groups are simple, solvable or nilpotent, from the groups of Mathlib. -/

namespace Odbas.Towers
open Binary
variable {G : Type*} [Group G]

/-! ### Simple groups -/

/-- It is enough to show a part that is neither everything nor only the neutral element. -/
theorem not_simple_of {S : Type*} {op : S → S → S} {e a b : S} {N : S → Prop} (n : Neutral op e) (h : Normal op e N)
    (ha : N a) (k : a ≠ e) (hb : ¬ N b) : ¬ Simple op := fun ⟨_, f, m, _, s⟩ => by
  obtain rfl : f = e := (n f).2.symm.trans (m e).1
  exact (s N h).elim (fun h => k (h a ha)) fun h => hb (h b)
theorem not_simple_subgroup (N : Subgroup G) [N.Normal] {a b : G} (ha : a ∈ N) (k : a ≠ 1) (hb : b ∉ N) :
    ¬ Simple ((· * ·) : G → G → G) :=
  not_simple_of (N := (· ∈ N)) Groups.neutral ⟨N.one_mem, fun _ _ => N.mul_mem,
    fun a b h i => eq_inv_of_mul_eq_one_right h ▸ N.inv_mem i,
    fun a b n h i => eq_inv_of_mul_eq_one_right h ▸ ‹N.Normal›.conj_mem n i a⟩ ha k hb
/-- What `f` sends to 1 is such a part. -/
theorem not_simple_hom {H : Type*} [Group H] (f : G →* H) {a b : G} (ha : f a = 1) (k : a ≠ 1) (hb : f b ≠ 1) :
    ¬ Simple ((· * ·) : G → G → G) := not_simple_subgroup f.ker ha k hb
/-- So are the elements that commute with all the others. -/
theorem not_simple_center {z : G} (h : ∀ a, a * z = z * a) (k : z ≠ 1) (c : ¬ Commutative ((· * ·) : G → G → G)) :
    ¬ Simple ((· * ·) : G → G → G) := fun s => by
  have : ∃ b, b ∉ Subgroup.center G := by
    by_contra n; push Not at n
    exact c fun a b => (Subgroup.mem_center_iff.mp (n b) a)
  obtain ⟨b, hb⟩ := this
  exact not_simple_subgroup (Subgroup.center G) (Subgroup.mem_center_iff.mpr h) k hb s
/-- When the operation is commutative: the elements whose n-th power is 1. -/
theorem not_simple_pow {G : Type*} [CommGroup G] (n : ℕ) {a b : G} (ha : a ^ n = 1) (k : a ≠ 1) (hb : b ^ n ≠ 1) :
    ¬ Simple ((· * ·) : G → G → G) := not_simple_hom (powMonoidHom n) ha k hb
theorem not_simple_one {S : Type*} [Subsingleton S] {op : S → S → S} : ¬ Simple op :=
  fun ⟨_, e, _, ⟨a, h⟩, _⟩ => h (Subsingleton.elim a e)
theorem simple [s : IsSimpleGroup G] : Simple ((· * ·) : G → G → G) := by
  obtain ⟨a, h⟩ := exists_ne (1 : G)
  refine ⟨⟨⟨⟨Groups.closed, Groups.associative⟩, Groups.unital⟩, Groups.inversible⟩, 1, Groups.neutral, ⟨a, h⟩, fun N ⟨o, m, i, c⟩ => ?_⟩
  let M : Subgroup G := ⟨⟨⟨{a | N a}, fun {a b} => m a b⟩, o⟩, fun {a} => i a a⁻¹ (mul_inv_cancel a)⟩
  have : M.Normal := ⟨fun n h g => c g g⁻¹ n (mul_inv_cancel g) (show N n from h)⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal M with h | h
  · exact .inl fun a k => Subgroup.mem_bot.mp (h ▸ (show a ∈ M from k))
  · exact .inr fun a => (show a ∈ M from h ▸ Subgroup.mem_top a)

/-! ### Solvable and nilpotent groups -/

theorem group : Binary.Group ((· * ·) : G → G → G) := ⟨⟨⟨Groups.closed, Groups.associative⟩, Groups.unital⟩, Groups.inversible⟩
theorem derived {n : ℕ} {a : G} (h : a ∈ derivedSeries G n) : Derived ((· * ·) : G → G → G) n a := by
  induction n generalizing a with
  | zero => exact .all a
  | succ n ih =>
    have h : a ∈ ⁅derivedSeries G n, derivedSeries G n⁆ := h
    rw [Subgroup.commutator_def] at h
    refine Subgroup.closure_induction (p := fun a _ => Derived ((· * ·) : G → G → G) (n + 1) a) ?_ ?_ ?_ ?_ h
    · rintro _ ⟨x, hx, y, hy, rfl⟩; exact .swap (ih hx) (ih hy) (by simp [commutatorElement_def])
    · exact .swap (ih (one_mem _)) (ih (one_mem _)) (by simp)
    · exact fun _ _ _ _ h k => .both h k
    · exact fun x hx h => inverse h
where
  inverse {n : ℕ} {x : G} (h : Derived ((· * ·) : G → G → G) (n + 1) x) : Derived ((· * ·) : G → G → G) (n + 1) x⁻¹ := by
    generalize e : n + 1 = m at h
    induction h with
    | all a => exact absurd e n.succ_ne_zero
    | @swap n a b c ha hb h =>
      refine .swap hb ha ?_
      have : c = a * b * (b * a)⁻¹ := eq_mul_inv_of_mul_eq h.symm
      rw [this]; group
    | both _ _ ih jh => rw [mul_inv_rev]; exact .both (jh e) (ih e)
theorem not_solvable (h : ¬ Group.IsSolvable G) : ¬ Solvable ((· * ·) : G → G → G) := fun ⟨_, e, n, m, k⟩ => by
  obtain rfl := Groups.only n
  exact h ⟨m, (Subgroup.eq_bot_iff_forall _).mpr fun a ha => k a (derived ha)⟩
/-- When each element of some part is `a ○ b ○ a⁻¹ ○ b⁻¹` for two elements of this part. -/
theorem not_solvable_perfect {K : G → Prop} (h : ∀ c, K c → ∃ a b, K a ∧ K b ∧ a * b = c * (b * a)) {c : G} (hc : K c) (n : c ≠ 1) :
    ¬ Solvable ((· * ·) : G → G → G) := fun ⟨_, e, m, N, k⟩ => by
  obtain rfl := Groups.only m
  have all : ∀ n c, K c → Derived ((· * ·) : G → G → G) n c := fun n => by
    induction n with
    | zero => exact fun c _ => .all c
    | succ n ih => intro c hc; obtain ⟨a, b, ha, hb, e⟩ := h c hc; exact .swap (ih a ha) (ih b hb) e
  exact n (k c (all N c hc))
/-- Twice is enough, when the elements of some part commute, and when all the `a ○ b ○ a⁻¹ ○ b⁻¹` are in this part. -/
theorem solvable_twice {P : G → Prop} (one : P 1) (mul : ∀ a b, P a → P b → P (a * b)) (h : ∀ a b, P (a * b * a⁻¹ * b⁻¹))
    (c : ∀ a b, P a → P b → a * b = b * a) : Solvable ((· * ·) : G → G → G) := by
  have first : ∀ n a, Derived ((· * ·) : G → G → G) n a → n ≠ 0 → P a := fun n a d => by
    induction d with
    | all => exact fun h => absurd rfl h
    | @swap n a b c _ _ e =>
      intro _
      have : c = a * b * a⁻¹ * b⁻¹ := by rw [eq_mul_inv_of_mul_eq (show c * (b * a) = a * b from e.symm)]; group
      rw [this]; exact h a b
    | both _ _ ih jh => exact fun h => mul _ _ (ih h) (jh h)
  have second : ∀ n a, Derived ((· * ·) : G → G → G) n a → n = 2 → a = 1 := fun n a d => by
    induction d with
    | all => exact fun h => nomatch h
    | @swap n a b d ha hb e =>
      intro k
      have e : a * b = d * (b * a) := e
      rw [c a b (first _ _ ha (by omega)) (first _ _ hb (by omega))] at e
      exact right_eq_mul.mp e
    | both _ _ ih jh => intro h; rw [ih h, jh h]; exact one_mul 1
  exact ⟨group, 1, Groups.neutral, 2, fun a h => second 2 a h rfl⟩
/-- When nothing new commutes up to some part, one never gets out of this part. -/
theorem not_nilpotent_of {K : G → Prop} (one : K 1) (h : ∀ a, (∀ b, ∃ c, K c ∧ a * b = c * (b * a)) → K a) {x : G} (hx : ¬ K x) :
    ¬ Nilpotent ((· * ·) : G → G → G) := fun ⟨_, e, m, N, k⟩ => by
  obtain rfl := Groups.only m
  have all : ∀ n a, CentralIn ((· * ·) : G → G → G) 1 n a → K a := fun n => by
    induction n with
    | zero => intro a h; rw [show a = 1 from h]; exact one
    | succ n ih => exact fun a k => h a fun b => (k b).imp fun c k => ⟨ih c k.1, k.2⟩
  exact hx (all N x (k x))

/-! ### Groups of permutations, and of matrices -/

theorem not_solvable_symmetric : ¬ Group.IsSolvable (Equiv.Perm (Fin 5)) := Equiv.Perm.fin_5_not_solvable
theorem not_solvable_alternating : ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := fun h => by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have := IsSimpleGroup.comm_iff_isSolvable.mpr h
  have := congrArg Subtype.val (this ⟨Equiv.swap 0 1 * Equiv.swap 0 2, by simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap]⟩
    ⟨Equiv.swap 0 1 * Equiv.swap 0 3, by simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap]⟩)
  exact absurd this (by decide)
/-- A bigger group is not solvable either. -/
theorem not_solvable_bigger {H : Type*} [Group H] (f : H →* G) (i : Function.Injective f) (h : ¬ Group.IsSolvable H) :
    ¬ Solvable ((· * ·) : G → G → G) := not_solvable fun _ => h (solvable_of_solvable_injective i)
theorem permMatrix_injective : Function.Injective (Matrix.permMatrixHom (n := Fin 5) (R := ℝ)) := fun s t h => by
  ext i : 1
  have h : (s⁻¹).permMatrix ℝ = (t⁻¹).permMatrix ℝ := h
  have h := congrFun (congrFun h (s i)) i
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some_inj] at h
  have one : s⁻¹ (s i) = i := s.symm_apply_apply i
  rw [if_pos one] at h
  by_contra n
  rw [if_neg fun e => n (Equiv.Perm.inv_eq_iff_eq.mp e)] at h
  exact one_ne_zero h

end Odbas.Towers
