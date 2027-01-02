import Mathlib.Data.Fintype.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sets.Opens
import Odbas.BooleanLattices
import Odbas.RelationMoves
import Odbas.Symmetries
import Odbas.UnaryPart

/-! What the proofs about the open sets of ℝ share. -/

namespace Odbas.OpenSets
open Relations TopologicalSpace

abbrev Open : Type := Opens ℝ

theorem ne : (⊥ : Open) ≠ ⊤ := bot_ne_top
theorem ne' : (⊤ : Open) ≠ ⊥ := top_ne_bot
theorem le_iff {a b : Open} : a ≤ b ↔ ∀ x, x ∈ a → x ∈ b := Iff.rfl

/-! ### The numbers below 0, and those above 0 -/

def left : Open := ⟨Set.Iio 0, isOpen_Iio⟩
def right : Open := ⟨Set.Ioi 0, isOpen_Ioi⟩
theorem mem_left {x : ℝ} : x ∈ left ↔ x < 0 := Iff.rfl
theorem mem_right {x : ℝ} : x ∈ right ↔ 0 < x := Iff.rfl
theorem mem_both {x : ℝ} : x ∈ left ⊔ right ↔ x ≠ 0 :=
  (show x ∈ left ⊔ right ↔ x < 0 ∨ 0 < x from Iff.rfl).trans lt_or_lt_iff_ne

/-- Around each number of an open set there are others, on both sides. -/
theorem around {a : Open} {x : ℝ} (h : x ∈ a) : (∃ y < x, y ∈ a) ∧ ∃ y > x, y ∈ a := by
  obtain ⟨ε, p, k⟩ := Metric.isOpen_iff.mp a.isOpen x h
  constructor
  · exact ⟨x - ε / 2, by linarith, k (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)⟩
  · exact ⟨x + ε / 2, by linarith, k (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)⟩
theorem apart : left ⊓ right = ⊥ := le_bot_iff.mp fun _ ⟨h, k⟩ => absurd (lt_trans (mem_left.mp h) (mem_right.mp k)) (lt_irrefl _)
theorem not_left : leftᶜ = right := le_antisymm
  (fun x h => by
    by_contra n
    obtain ⟨y, l, k⟩ := (around h).1
    have : y ∈ left ⊓ leftᶜ := ⟨mem_left.mpr (lt_of_lt_of_le l (not_lt.mp n)), k⟩
    rw [inf_compl_self] at this; exact this)
  (le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr apart))
theorem not_right : rightᶜ = left := le_antisymm
  (fun x h => by
    by_contra n
    obtain ⟨y, l, k⟩ := (around h).2
    have : y ∈ right ⊓ rightᶜ := ⟨mem_right.mpr (lt_of_le_of_lt (not_lt.mp n) l), k⟩
    rw [inf_compl_self] at this; exact this)
  (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr apart))
theorem not_both : (left ⊔ right)ᶜ = ⊥ := by rw [compl_sup, not_left, not_right, inf_comm, apart]
theorem both_ne : left ⊔ right ≠ ⊤ := fun h => mem_both.mp (show (0 : ℝ) ∈ left ⊔ right by rw [h]; trivial) rfl
theorem left_ne_bot : left ≠ ⊥ := fun h => (show (-1 : ℝ) ∈ (⊥ : Open) from h ▸ mem_left.mpr (by norm_num))
theorem right_ne_bot : right ≠ ⊥ := fun h => (show (1 : ℝ) ∈ (⊥ : Open) from h ▸ mem_right.mpr (by norm_num))
theorem left_ne_top : left ≠ ⊤ := fun h => absurd (mem_left.mp (show (1 : ℝ) ∈ left from h ▸ trivial)) (by norm_num)
theorem right_ne_top : right ≠ ⊤ := fun h => absurd (mem_right.mp (show (-1 : ℝ) ∈ right from h ▸ trivial)) (by norm_num)
theorem left_right : ¬ left ≤ right := fun h => left_ne_bot (le_bot_iff.mp (apart ▸ le_inf le_rfl h))
theorem right_left : ¬ right ≤ left := fun h => right_ne_bot (le_bot_iff.mp (apart ▸ le_inf h le_rfl))
theorem chain : Chain ((· < ·) : Open → Open → Prop) := Bounded.Strict.chain left_ne_bot left_ne_top

/-! ### Five open sets, which are enough to refute most of what fails -/

inductive Five | none | left | right | both | all
  deriving DecidableEq, Fintype
def Five.set : Five → Open
  | .none => ⊥
  | .left => OpenSets.left
  | .right => OpenSets.right
  | .both => OpenSets.left ⊔ OpenSets.right
  | .all => ⊤
def Five.not : Five → Five
  | .none => .all
  | .left => .right
  | .right => .left
  | _ => .none
def Five.imp : Five → Five → Five
  | .none, _ | _, .all | .left, .left | .right, .right | .both, .both | .left, .both | .right, .both => .all
  | .all, a => a
  | .left, _ => .right
  | .right, _ => .left
  | .both, a => a
theorem Five.injective {a b : Five} (h : a.set = b.set) : a = b := by
  have l := left_ne_bot; have r := right_ne_bot; have l' := left_ne_top; have r' := right_ne_top
  have lr : OpenSets.left ≠ OpenSets.right := fun h => left_right h.le
  have bl : OpenSets.left ⊔ OpenSets.right ≠ OpenSets.left := fun h => right_left (sup_eq_left.mp h)
  have br : OpenSets.left ⊔ OpenSets.right ≠ OpenSets.right := fun h => left_right (sup_eq_right.mp h)
  have bb : OpenSets.left ⊔ OpenSets.right ≠ ⊥ := fun h => l (sup_eq_bot_iff.mp h).1
  cases a <;> cases b <;> first | rfl | exact absurd h (by assumption) | exact absurd h.symm (by assumption) | exact absurd h ne | exact absurd h ne' | exact absurd h both_ne | exact absurd h.symm both_ne
theorem left_imp {a : Open} (h : a ⊓ left = ⊥) : left ⇨ a = right := le_antisymm
  (not_left ▸ le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr (le_bot_iff.mp (h ▸ le_inf ((inf_comm _ _).le.trans himp_inf_le) inf_le_left))))
  (le_himp_iff.mpr (by rw [inf_comm, apart]; exact bot_le))
theorem right_imp {a : Open} (h : a ⊓ right = ⊥) : right ⇨ a = left := le_antisymm
  (not_right ▸ le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr (le_bot_iff.mp (h ▸ le_inf ((inf_comm _ _).le.trans himp_inf_le) inf_le_left))))
  (le_himp_iff.mpr (by rw [apart]; exact bot_le))
theorem five_not : UnaryPart.Of ((·ᶜ) : Open → Open) Five.not Five.set := ⟨Five.injective, fun a => by
  cases a
  exacts [compl_bot, not_left, not_right, not_both, compl_top]⟩
theorem five_imp : Part.Of ((· ⇨ ·) : Open → Open → Open) Five.imp Five.set := ⟨Five.injective, fun a b => by
  cases a <;> cases b <;> simp only [Five.set, Five.imp, bot_himp, himp_top, top_himp, himp_self, himp_bot, not_left, not_right, not_both]
  · exact left_imp (by rw [inf_comm, apart])
  · exact himp_eq_top_iff.mpr le_sup_left
  · exact right_imp apart
  · exact himp_eq_top_iff.mpr le_sup_right
  · rw [sup_himp_distrib, himp_self, top_inf_eq]; exact right_imp apart
  · rw [sup_himp_distrib, himp_self, inf_top_eq]; exact left_imp (by rw [inf_comm, apart])
  · exact compl_top⟩

/-! ### Changing the sign of each number -/

def turned (a : Open) : Open := ⟨{x | -x ∈ a}, a.isOpen.preimage continuous_neg⟩
theorem turned_turned (a : Open) : turned (turned a) = a := Opens.ext (Set.ext fun x => by show - -x ∈ a ↔ _; rw [neg_neg]; rfl)
theorem turned_left : turned left ≠ left := fun h => absurd
  (mem_left.mp (show (1 : ℝ) ∈ left from h ▸ (show (-1 : ℝ) < 0 by norm_num))) (by norm_num)
theorem turned_le {a b : Open} (h : a ≤ b) : turned a ≤ turned b := fun _ k => h k
theorem turned_imp (a b : Open) : turned (a ⇨ b) = turned a ⇨ turned b := le_antisymm
  (le_himp_iff.mpr (turned_le (a := (a ⇨ b) ⊓ a) himp_inf_le))
  (by
    have : turned (turned a ⇨ turned b) ≤ a ⇨ b := le_himp_iff.mpr (by
      have := turned_le (a := (turned a ⇨ turned b) ⊓ turned a) himp_inf_le
      rw [turned_turned] at this
      exact le_trans (b := turned ((turned a ⇨ turned b) ⊓ turned a)) (le_of_eq (congrArg (turned (turned a ⇨ turned b) ⊓ ·) (turned_turned a).symm)) this)
    have := turned_le this; rwa [turned_turned] at this)

/-! ### An interval for each whole number -/

/-- All the numbers from n to n + 1, without these, for each n of a list. -/
def listed (s : Finset ℕ) : Open := ⟨⋃ n ∈ s, Set.Ioo (n : ℝ) (n + 1), isOpen_biUnion fun _ _ => isOpen_Ioo⟩
theorem mem_listed {s : Finset ℕ} {x : ℝ} : x ∈ listed s ↔ ∃ n ∈ s, (n : ℝ) < x ∧ x < n + 1 := by
  show x ∈ ⋃ n ∈ s, Set.Ioo (n : ℝ) (n + 1) ↔ _
  simp only [Set.mem_iUnion, Set.mem_Ioo, exists_prop]
theorem listed_le {s t : Finset ℕ} : listed s ≤ listed t ↔ s ⊆ t := by
  constructor
  · intro h n m
    obtain ⟨k, l, p, q⟩ := mem_listed.mp (h (mem_listed.mpr ⟨n, m, show (n : ℝ) < n + 1 / 2 by linarith, by linarith⟩))
    have a : k < n + 1 := by exact_mod_cast (by linarith : (k : ℝ) < n + 1)
    have b : n < k + 1 := by exact_mod_cast (by linarith : (n : ℝ) < k + 1)
    rwa [show n = k by omega]
  · intro h x m; obtain ⟨n, k, l⟩ := mem_listed.mp m; exact mem_listed.mpr ⟨n, h k, l⟩
theorem listed_lt {s t : Finset ℕ} : listed s < listed t ↔ s ⊂ t := by
  rw [lt_iff_le_not_ge, listed_le, listed_le]; rfl
theorem listed_eq {s t : Finset ℕ} : listed s = listed t ↔ s = t := by rw [le_antisymm_iff, listed_le, listed_le, ← subset_antisymm_iff]
macro "compare_lists" : tactic => `(tactic| (simp only [listed_lt, listed_le, listed_eq, ne_eq]; decide))
def single (n : ℕ) : Open := listed {n}
theorem single_le {m n : ℕ} : single m ≤ single n ↔ m = n := listed_le.trans Finset.singleton_subset_singleton
theorem single_ne_bot (n : ℕ) : single n ≠ ⊥ := fun h => by
  have : single n ≤ single (n + 1) := h ▸ bot_le
  exact absurd (single_le.mp this) (by omega)
theorem single_ne_top (n : ℕ) : single n ≠ ⊤ := fun h => by
  have : single (n + 1) ≤ single n := h ▸ le_top
  exact absurd (single_le.mp this) (by omega)

/-- Nothing is between all numbers but 0 and all numbers. -/
theorem nothing_between : ¬ ∃ x, left ⊔ right < x ∧ x < ⊤ := fun ⟨x, h, k⟩ => by
  have n : (0 : ℝ) ∉ x := fun m => k.ne (top_le_iff.mp fun y _ => by
    by_cases e : y = 0
    · rwa [e]
    · exact h.le (mem_both.mpr e))
  exact h.not_ge fun y m => mem_both.mpr fun e => n (e ▸ m)
def above (n : ℕ) : Open := ⟨Set.Ioi (n : ℝ), isOpen_Ioi⟩
def under (n : ℕ) : Open := ⟨Set.Iio (n : ℝ), isOpen_Iio⟩
theorem descends (n : ℕ) : above (n + 1) < above n :=
  Set.Ioi_ssubset_Ioi (by push_cast; linarith : (n : ℝ) < (n + 1 : ℕ))
theorem climbs (n : ℕ) : under n < under (n + 1) :=
  Set.Iio_ssubset_Iio (by push_cast; linarith : (n : ℝ) < (n + 1 : ℕ))

end Odbas.OpenSets
