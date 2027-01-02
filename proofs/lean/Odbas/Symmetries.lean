import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Order.WellFounded
import Odbas.Partial
import Odbas.Residues
import Odbas.SetOperations

/-! The symmetries of an operation: how the elements can be moved around so that its results move along.
An operation is rigid when nothing can move. -/

namespace Odbas.Symmetries

/-! ### How to show that something can move -/

section
variable {S : Type*} {op : S → S → S} {part : S → S → S → Prop}
/-- It is enough to have a movement that goes back when it is done twice. -/
theorem not_rigid (f : S → S) (back : ∀ a, f (f a) = a) (hom : ∀ a b, f (op a b) = op (f a) (f b)) {a : S} (n : f a ≠ a) :
    ¬ Binary.Rigid op := fun r => n (r f f back back hom a)
theorem not_rigid_pair (f g : S → S) (back : ∀ a, g (f a) = a) (forth : ∀ a, f (g a) = a) (hom : ∀ a b, f (op a b) = op (f a) (f b))
    {a : S} (n : f a ≠ a) : ¬ Binary.Rigid op := fun r => n (r f g back forth hom a)
theorem not_rigid_part (f : S → S) (back : ∀ a, f (f a) = a) (hom : ∀ a b v, part a b v → part (f a) (f b) (f v)) {a : S} (n : f a ≠ a) :
    ¬ Partial.Rigid part := fun r => n (r f f back back (fun a b v => ⟨hom a b v, fun h => by
      have := hom _ _ _ h; rwa [back, back, back] at this⟩) a)
theorem not_rigid_part_pair (f g : S → S) (back : ∀ a, g (f a) = a) (forth : ∀ a, f (g a) = a)
    (hom : ∀ a b v, part a b v → part (f a) (f b) (f v)) (moh : ∀ a b v, part a b v → part (g a) (g b) (g v)) {a : S} (n : f a ≠ a) :
    ¬ Partial.Rigid part := fun r => n (r f g back forth (fun a b v => ⟨hom a b v, fun h => by
      have := moh _ _ _ h; rwa [back, back, back] at this⟩) a)
theorem rigid_one [Subsingleton S] : Binary.Rigid op := fun _ _ _ _ _ _ => Subsingleton.elim _ _
end

/-! ### Where nothing can move -/

/-- Numbers that can be counted from the least one have to stay in their place. -/
theorem well {S : Type*} [LinearOrder S] [WellFoundedLT S] {f g : S → S} (back : ∀ a, g (f a) = a) (forth : ∀ a, f (g a) = a)
    (mono : ∀ a b, a ≤ b → f a ≤ f b) (a : S) : f a = a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have inj {x y : S} (h : f x = f y) : x = y := by rw [← back x, h, back]
    rcases lt_trichotomy (f a) a with l | e | l
    · exact inj (ih _ l)
    · exact e
    · rcases lt_or_ge (g a) a with k | k
      · have := ih _ k; rw [forth] at this; rw [← this] at k; exact absurd k (lt_irrefl _)
      · have := mono _ _ k; rw [forth] at this; exact absurd l (not_lt.mpr this)
theorem rigid_min {S : Type*} [LinearOrder S] [WellFoundedLT S] : Binary.Rigid (min : S → S → S) := fun _ _ b k h =>
  well b k fun x y l => by have := h x y; rw [min_eq_left l] at this; rw [this]; exact min_le_right _ _
theorem rigid_max {S : Type*} [LinearOrder S] [WellFoundedLT S] : Binary.Rigid (max : S → S → S) := fun _ _ b k h =>
  well b k fun x y l => by have := h x y; rw [max_eq_right l] at this; rw [this]; exact le_max_left _ _
/-- The same for the remainders 0, …, n − 1. -/
theorem residues {n : ℕ} [NeZero n] {f g : ZMod n → ZMod n} (back : ∀ a, g (f a) = a) (forth : ∀ a, f (g a) = a)
    (mono : ∀ a b : ZMod n, a.val ≤ b.val → (f a).val ≤ (f b).val) (a : ZMod n) : f a = a := by
  letI : LinearOrder (ZMod n) := LinearOrder.lift' ZMod.val (ZMod.val_injective n)
  haveI : WellFoundedLT (ZMod n) := ⟨(InvImage.wf ZMod.val Nat.lt_wfRel.wf).apply⟩
  exact well back forth mono a
theorem residues_min {n : ℕ} [NeZero n] : Binary.Rigid (Residues.lift min : ZMod n → ZMod n → ZMod n) := fun _ _ b k h =>
  residues b k fun x y l => by
    have := h x y
    simp only [Residues.lift, min_eq_left l, ZMod.natCast_zmod_val] at this
    rw [this, ZMod.val_cast_of_lt (Residues.min_lt _ _ (ZMod.val_lt _) (ZMod.val_lt _))]; exact min_le_right _ _
theorem residues_max {n : ℕ} [NeZero n] : Binary.Rigid (Residues.lift max : ZMod n → ZMod n → ZMod n) := fun _ _ b k h =>
  residues b k fun x y l => by
    have := h x y
    simp only [Residues.lift, max_eq_right l, ZMod.natCast_zmod_val] at this
    rw [this, ZMod.val_cast_of_lt (Residues.max_lt _ _ (ZMod.val_lt _) (ZMod.val_lt _))]; exact le_max_left _ _
/-- Each natural number is a sum of 1s, and only 1 can take the place of 1. -/
theorem counted {f g : ℕ → ℕ} (forth : ∀ a, f (g a) = a) (add : ∀ a b, f (a + b) = f a + f b) (a : ℕ) : f a = a := by
  have z : f 0 = 0 := by have := add 0 0; rw [Nat.add_zero] at this; omega
  have all : ∀ n, f n = n * f 1 := fun n => by
    induction n with
    | zero => rw [z, Nat.zero_mul]
    | succ n ih => rw [add, ih, Nat.succ_mul]
  have one : f 1 = 1 := by have := forth 1; rw [all] at this; exact Nat.eq_one_of_mul_eq_one_left this
  rw [all, one, Nat.mul_one]
theorem nat_add : Binary.Rigid ((· + ·) : ℕ → ℕ → ℕ) := fun _ _ _ k h => counted k h

/-- The same for what is less than what, when 0 does not count. -/
theorem residues_lt {n : ℕ} [NeZero n] {f g : ZMod n → ZMod n} (back : ∀ a, g (f a) = a) (forth : ∀ a, f (g a) = a)
    (mono : ∀ a b : ZMod n, a.val < b.val → (f a).val < (f b).val) (a : ZMod n) : f a = a :=
  residues back forth (fun a b h => by
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact (mono a b h).le
    · rw [ZMod.val_injective n h]) a
theorem residues_mod {n : ℕ} [NeZero n] :
    Partial.Rigid (fun a b c => b ≠ 0 ∧ ((a.val % b.val : ℕ) : ZMod n) = c : ZMod n → ZMod n → ZMod n → Prop) := fun f _ b k h =>
  residues_lt b k fun x y l => by
    -- x is the remainder of x by y
    have y0 : y ≠ 0 := fun e => by rw [e, ZMod.val_zero] at l; exact absurd l (Nat.not_lt_zero _)
    obtain ⟨n0, e⟩ := (h x y x).mp ⟨y0, by rw [Nat.mod_eq_of_lt l, ZMod.natCast_zmod_val]⟩
    have p : 0 < (f y).val := Nat.pos_of_ne_zero fun z => n0 ((ZMod.val_eq_zero _).mp z)
    have m := Nat.mod_lt (f x).val p
    rw [← e, ZMod.val_cast_of_lt (m.trans (ZMod.val_lt _))]; exact m
theorem nat_mod : Partial.Rigid (fun a b c => b ≠ 0 ∧ a % b = c : Nat → Nat → Nat → Prop) := fun f _ b k h =>
  well b k fun x y l => by
    rcases Nat.lt_or_eq_of_le l with l | l
    · obtain ⟨n0, e⟩ := (h x y x).mp ⟨by omega, Nat.mod_eq_of_lt l⟩
      rw [← e]; exact (Nat.mod_lt _ (Nat.pos_of_ne_zero n0)).le
    · rw [l]
/-- Numbers of both signs, when the positive ones cannot move. -/
theorem both_signs {f g : ℤ → ℤ} (back : ∀ a, g (f a) = a) (pos : ∀ n : ℕ, f n = n) (abs : ∀ a, (f a).natAbs = a.natAbs) (a : ℤ) : f a = a := by
  rcases Int.le_total 0 a with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h; exact pos n
  · by_contra n
    have e : f a = f (a.natAbs : ℤ) := by rw [pos]; have := abs a; omega
    have := (back a).symm.trans ((congrArg g e).trans (back _))
    have := abs a; omega
/-- What only gives the distance leaves the sums. -/
private theorem distances {f g : ℕ → ℕ} (back : ∀ a, g (f a) = a) (h : ∀ a b : ℕ, f (((a : ℤ) - b).natAbs) = ((f a : ℤ) - f b).natAbs) (a b : ℕ) :
    f (a + b) = f a + f b := by
  have z : f 0 = 0 := by have := h 0 0; simpa using this
  have s := h (a + b) b
  have t := h (a + b) a
  rw [show (((a + b : ℕ) : ℤ) - b).natAbs = a by omega] at s
  rw [show (((a + b : ℕ) : ℤ) - a).natAbs = b by omega] at t
  by_cases c0 : f (a + b) = 0
  · have : a + b = 0 := by have := back (a + b); rw [c0] at this; rw [← this]; exact (congrArg g z).symm.trans (back 0)
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    rw [z]
  · omega
theorem nat_distance {op : ℕ → ℕ → ℕ} (d : ∀ a b : ℕ, op a b = ((a : ℤ) - b).natAbs) : Binary.Rigid op := fun f g b k h =>
  counted k (distances b fun x y => by rw [← d, ← d, h])
theorem int_distance : Binary.Rigid (fun a b => ((a - b).natAbs : Int) : Int → Int → Int) := fun f g b k h => by
  have z : f 0 = 0 := by have h : f ((0 - 0 : ℤ).natAbs : ℤ) = ((f 0 - f 0).natAbs : ℤ) := h 0 0; simpa using h
  have abs (a : ℤ) : f (a.natAbs : ℤ) = ((f a).natAbs : ℤ) := by have h : f ((a - 0 : ℤ).natAbs : ℤ) = ((f a - f 0).natAbs : ℤ) := h a 0; simpa [z] using h
  have zg : g 0 = 0 := (congrArg g z).symm.trans (b 0)
  have hg (x y : ℤ) : g ((x - y).natAbs : ℤ) = ((g x - g y).natAbs : ℤ) := by
    have h : f ((g x - g y).natAbs : ℤ) = ((f (g x) - f (g y)).natAbs : ℤ) := h (g x) (g y)
    rw [k, k] at h; rw [← h, b]
  have absg (a : ℤ) : g (a.natAbs : ℤ) = ((g a).natAbs : ℤ) := by have := hg a 0; simpa [zg] using this
  have nf (n : ℕ) : ((f n).natAbs : ℤ) = f n := by have := abs n; rw [Int.natAbs_natCast] at this; exact this.symm
  have ng (n : ℕ) : ((g n).natAbs : ℤ) = g n := by have := absg n; rw [Int.natAbs_natCast] at this; exact this.symm
  have pos (n : ℕ) : f n = n := by
    have := counted (f := fun n => (f n).natAbs) (g := fun n => (g n).natAbs) (fun n => by
        show (f ((g n).natAbs : ℤ)).natAbs = n; rw [ng, k, Int.natAbs_natCast])
      (distances (g := fun n => (g n).natAbs) (fun n => by show (g ((f n).natAbs : ℤ)).natAbs = n; rw [nf, b, Int.natAbs_natCast]) fun x y => by
        have h : f (((x : ℤ) - y).natAbs : ℤ) = ((f x - f y).natAbs : ℤ) := h x y
        show (f (((x : ℤ) - y).natAbs : ℤ)).natAbs = (((f x).natAbs : ℤ) - ((f y).natAbs : ℤ)).natAbs
        rw [h, nf, nf, Int.natAbs_natCast]) n
    have this : (f n).natAbs = n := this
    rw [← nf, this]
  exact both_signs b pos fun a => by have := abs a; rw [pos] at this; exact_mod_cast this.symm
theorem nat_mean : Partial.Rigid (fun a b c => a + b = 2 * c : Nat → Nat → Nat → Prop) := fun f g b k h => by
  have step (n : ℕ) : f n + f (n + 2) = 2 * f (n + 1) := (h n (n + 2) (n + 1)).mp (by omega)
  have line (n : ℕ) : (f n : ℤ) = f 0 + n * ((f 1 : ℤ) - f 0) ∧ (f (n + 1) : ℤ) = f 0 + (n + 1) * ((f 1 : ℤ) - f 0) := by
    induction n with
    | zero => constructor <;> push_cast <;> ring
    | succ n ih =>
      refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
      have := step n
      have : (f (n + 1 + 1) : ℤ) = 2 * f (n + 1) - f n := by have : (f n : ℤ) + f (n + 2) = 2 * f (n + 1) := by exact_mod_cast this
                                                             linarith
      rw [this, ih.1, ih.2]; push_cast; ring
  -- the line goes up, by 1 as all numbers have to be there, and from 0
  have up : 0 < (f 1 : ℤ) - f 0 := by
    rcases lt_trichotomy ((f 1 : ℤ) - f 0) 0 with l | l | l
    · have := (line (f 0 + 1)).1; push_cast at this; nlinarith [Int.natCast_nonneg (f (f 0 + 1)), Int.natCast_nonneg (f 0)]
    · have : f 1 = f 0 := by omega
      have := (b 1).symm.trans ((congrArg g this).trans (b 0)); omega
    · exact l
  have least : f 0 = 0 := by
    have := (line (g 0)).1; rw [k] at this
    have := mul_nonneg (Int.natCast_nonneg (g 0)) up.le
    push_cast at *; omega
  have one : (f 1 : ℤ) - f 0 = 1 := by
    have := (line (g 1)).1; rw [k, least] at this
    have : (g 1 : ℤ) * ((f 1 : ℤ) - f 0) = 1 := by rw [least]; push_cast at this ⊢; linarith
    exact Int.eq_one_of_mul_eq_one_left up.le this
  intro n
  have := (line n).1; rw [one, least] at this; push_cast at this; omega
theorem int_mod : Partial.Rigid (fun a b c => b ≠ 0 ∧ a % b = c : Int → Int → Int → Prop) := fun f g b k h => by
  have nonneg {f g : ℤ → ℤ} (k : ∀ a, f (g a) = a) (h : ∀ a b v : ℤ, (b ≠ 0 ∧ a % b = v) → (f b ≠ 0 ∧ f a % f b = f v)) (n : ℕ) : 0 ≤ f n := by
    obtain ⟨n0, e⟩ := h n (n + 1) n ⟨by omega, Int.emod_eq_of_lt (by omega) (by omega)⟩
    rw [← e]; exact Int.emod_nonneg _ n0
  have hg (a x v : ℤ) (i : x ≠ 0 ∧ a % x = v) : g x ≠ 0 ∧ g a % g x = g v := (h _ _ _).mpr (by rw [k, k, k]; exact i)
  have nf := nonneg k fun a b v => (h a b v).mp
  have ng := nonneg b hg
  have pos (n : ℕ) : f n = n := by
    have cf (n : ℕ) : ((f n).toNat : ℤ) = f n := Int.toNat_of_nonneg (nf n)
    have cg (n : ℕ) : ((g n).toNat : ℤ) = g n := Int.toNat_of_nonneg (ng n)
    have := well (f := fun n : ℕ => (f n).toNat) (g := fun n : ℕ => (g n).toNat)
      (fun n => by show (g ((f n).toNat : ℤ)).toNat = n; rw [cf, b, Int.toNat_natCast]) (fun n => by show (f ((g n).toNat : ℤ)).toNat = n; rw [cg, k, Int.toNat_natCast])
      (fun x y l => by
        show (f x).toNat ≤ (f y).toNat
        rcases Nat.lt_or_eq_of_le l with l | l
        · obtain ⟨n0, e⟩ := (h x y x).mp ⟨by omega, Int.emod_eq_of_lt (by omega) (by omega)⟩
          have := Int.emod_lt_of_pos (f x) (lt_of_le_of_ne (nf y) n0.symm)
          omega
        · rw [l]) n
    have this : (f n).toNat = n := this
    rw [← cf, this]
  refine both_signs b pos fun a => ?_
  -- a number and its opposite give the same remainders
  by_cases a0 : a = 0
  · rw [a0]; exact congrArg Int.natAbs (pos 0)
  have fa0 : f a ≠ 0 := ((h 0 a 0).mp ⟨a0, Int.zero_emod a⟩).1
  apply le_antisymm
  · -- |a| gives 0
    obtain ⟨_, e⟩ := (h a.natAbs a 0).mp ⟨a0, by rw [← Int.emod_neg]; rcases Int.natAbs_eq a with q | q <;> (nth_rw 2 [q]; simp)⟩
    rw [pos, show f 0 = 0 from pos 0] at e
    have := Int.natAbs_dvd_natAbs.mpr (Int.dvd_of_emod_eq_zero e)
    rw [Int.natAbs_natCast] at this; exact Nat.le_of_dvd (by omega) this
  · obtain ⟨_, e⟩ := (h (f a).natAbs a 0).mpr ⟨fa0, by
      rw [pos, show f 0 = 0 from pos 0]; exact Int.emod_eq_zero_of_dvd (Int.dvd_natAbs.mpr dvd_rfl)⟩
    have := Int.natAbs_dvd_natAbs.mpr (Int.dvd_of_emod_eq_zero e)
    rw [Int.natAbs_natCast] at this; exact Nat.le_of_dvd (by omega) this

/-! ### Numbers that are made of prime numbers: 2 and 3 can take the place of each other -/

/-- `n`, with 2 in place of 3 and 3 in place of 2 in its prime factors. -/
def swap (n : ℕ) : ℕ := if n = 0 then 0 else n.factorization.prod fun p k => (if p = 2 then 3 else if p = 3 then 2 else p) ^ k
theorem swap_zero : swap 0 = 0 := rfl
theorem swap_mul (m n : ℕ) : swap (m * n) = swap m * swap n := by
  by_cases hm : m = 0
  · rw [hm, Nat.zero_mul, swap_zero, Nat.zero_mul]
  by_cases hn : n = 0
  · rw [hn, Nat.mul_zero, swap_zero, Nat.mul_zero]
  rw [swap, swap, swap, if_neg hm, if_neg hn, if_neg (Nat.mul_ne_zero hm hn), Nat.factorization_mul hm hn,
    Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _]
theorem swap_one : swap 1 = 1 := by simp [swap]
theorem swap_prime {p : ℕ} (h : p.Prime) : swap p = if p = 2 then 3 else if p = 3 then 2 else p := by
  rw [swap, if_neg h.ne_zero, h.factorization,
    Finsupp.prod_single_index (h := fun p k => (if p = 2 then 3 else if p = 3 then 2 else p) ^ k) (pow_zero _), pow_one]
theorem swap_swap (n : ℕ) : swap (swap n) = n := by
  induction n using Nat.recOnMul with
  | zero => rfl
  | one => rw [swap_one, swap_one]
  | prime p h =>
    rw [swap_prime h]
    split_ifs with a b
    · rw [swap_prime Nat.prime_three, a]; rfl
    · rw [swap_prime Nat.prime_two, b]; rfl
    · rw [swap_prime h, if_neg a, if_neg b]
  | mul a b ha hb => rw [swap_mul, swap_mul, ha, hb]
theorem swap_two : swap 2 = 3 := by rw [swap_prime Nat.prime_two]; rfl
theorem swap_ne {n : ℕ} (h : n ≠ 0) : swap n ≠ 0 := fun e => h (by rw [← swap_swap n, e, swap_zero])
theorem swap_dvd {m n : ℕ} : swap m ∣ swap n ↔ m ∣ n := by
  have one {m n : ℕ} (h : m ∣ n) : swap m ∣ swap n := by obtain ⟨k, rfl⟩ := h; exact ⟨swap k, swap_mul _ _⟩
  exact ⟨fun h => by have := one h; rwa [swap_swap, swap_swap] at this, one⟩
theorem swap_gcd (m n : ℕ) : swap (m.gcd n) = (swap m).gcd (swap n) := by
  refine Nat.dvd_antisymm (Nat.dvd_gcd (swap_dvd.mpr (Nat.gcd_dvd_left _ _)) (swap_dvd.mpr (Nat.gcd_dvd_right _ _))) ?_
  rw [← swap_swap ((swap m).gcd (swap n)), swap_dvd]
  exact Nat.dvd_gcd (by rw [← swap_dvd, swap_swap]; exact Nat.gcd_dvd_left _ _) (by rw [← swap_dvd, swap_swap]; exact Nat.gcd_dvd_right _ _)
theorem swap_lcm (m n : ℕ) : swap (m.lcm n) = (swap m).lcm (swap n) := by
  refine Nat.dvd_antisymm ?_ (Nat.lcm_dvd (swap_dvd.mpr (Nat.dvd_lcm_left _ _)) (swap_dvd.mpr (Nat.dvd_lcm_right _ _)))
  rw [← swap_swap ((swap m).lcm (swap n)), swap_dvd]
  exact Nat.lcm_dvd (by rw [← swap_dvd, swap_swap]; exact Nat.dvd_lcm_left _ _) (by rw [← swap_dvd, swap_swap]; exact Nat.dvd_lcm_right _ _)
theorem nat_mul : ¬ Binary.Rigid ((· * ·) : ℕ → ℕ → ℕ) := not_rigid swap swap_swap swap_mul (a := 2) (by rw [swap_two]; decide)
theorem nat_gcd : ¬ Binary.Rigid Nat.gcd := not_rigid swap swap_swap swap_gcd (a := 2) (by rw [swap_two]; decide)
theorem nat_lcm : ¬ Binary.Rigid Nat.lcm := not_rigid swap swap_swap swap_lcm (a := 2) (by rw [swap_two]; decide)
theorem nat_div : ¬ Partial.Rigid (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Nat → Nat → Nat → Prop) :=
  not_rigid_part swap swap_swap (fun a b v ⟨n, ⟨k, d⟩, e⟩ => by
    subst d; rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero n)] at e; subst e
    exact ⟨swap_ne n, ⟨swap k, swap_mul _ _⟩, by rw [swap_mul, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (swap_ne n))]⟩)
    (a := 2) (by rw [swap_two]; decide)

/-! ### Numbers of both signs: the sign can change as many times as 2 divides the number -/

/-- `a`, with the other sign when 2 divides it 1, 3, 5… times. -/
noncomputable def twist (a : ℤ) : ℤ := (-1) ^ padicValInt 2 a * a
private theorem signs (n : ℕ) : (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := neg_one_pow_eq_or ℤ n
private theorem valuation (n : ℕ) (a : ℤ) : padicValInt 2 ((-1) ^ n * a) = padicValInt 2 a := by
  rcases signs n with h | h <;> rw [h] <;> simp [padicValInt]
theorem twist_twist (a : ℤ) : twist (twist a) = a := by
  rw [twist, twist, valuation, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
theorem twist_mul (a b : ℤ) : twist (a * b) = twist a * twist b := by
  by_cases ha : a = 0
  · simp [ha, twist]
  by_cases hb : b = 0
  · simp [hb, twist]
  rw [twist, twist, twist, padicValInt.mul ha hb, pow_add]; ring
theorem twist_two : twist 2 = -2 := by
  have : padicValInt 2 2 = 1 := by simpa using padicValInt.self (p := 2) one_lt_two
  rw [twist, this]; rfl
theorem twist_ne {a : ℤ} (h : a ≠ 0) : twist a ≠ 0 := fun e => h (by rw [← twist_twist a, e]; simp [twist])
theorem int_mul : ¬ Binary.Rigid ((· * ·) : ℤ → ℤ → ℤ) := not_rigid twist twist_twist twist_mul (a := 2) (by rw [twist_two]; decide)
theorem int_div : ¬ Partial.Rigid (fun a b c => b ≠ 0 ∧ b ∣ a ∧ a / b = c : Int → Int → Int → Prop) :=
  not_rigid_part twist twist_twist (fun a b v ⟨n, ⟨k, d⟩, e⟩ => by
    subst d; rw [Int.mul_ediv_cancel_left _ n] at e; subst e
    exact ⟨twist_ne n, ⟨twist k, twist_mul _ _⟩, by rw [twist_mul, Int.mul_ediv_cancel_left _ (twist_ne n)]⟩)
    (a := 2) (by rw [twist_two]; decide)

/-! ### Sets: ∅ and {∅} can take the place of each other, as elements -/

section
open Classical in
/-- What ∅ and {∅} become. -/
noncomputable def other (x : ZFSet.{0}) : ZFSet.{0} := if x = ∅ then {∅} else if x = {∅} then ∅ else x
private theorem one_ne : ({∅} : ZFSet.{0}) ≠ ∅ := Sets.singleton_ne_empty ∅
theorem other_other (x : ZFSet.{0}) : other (other x) = x := by
  by_cases a : x = ∅
  · rw [a, other, other, if_pos rfl, if_neg one_ne, if_pos rfl]
  by_cases b : x = {∅}
  · rw [b, other, other, if_neg one_ne, if_pos rfl, if_pos rfl]
  rw [other, other, if_neg a, if_neg b, if_neg a, if_neg b]
open Classical in
noncomputable def elements (s : ZFSet.{0}) : ZFSet.{0} := ZFSet.sep (fun x => other x ∈ s) (s ∪ {∅, {∅}})
theorem mem_elements {s x : ZFSet.{0}} : x ∈ elements s ↔ other x ∈ s := by
  rw [elements, ZFSet.mem_sep]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rw [ZFSet.mem_union, ZFSet.mem_pair]
  by_cases a : x = ∅
  · exact .inr (.inl a)
  by_cases b : x = {∅}
  · exact .inr (.inr b)
  rw [other, if_neg a, if_neg b] at h; exact .inl h
theorem elements_elements (s : ZFSet.{0}) : elements (elements s) = s := by ext x; rw [mem_elements, mem_elements, other_other]
theorem elements_ne : elements {∅} ≠ {∅} := fun h => by
  have := ZFSet.ext_iff.mp h ∅
  rw [mem_elements, other, if_pos rfl, ZFSet.mem_singleton, ZFSet.mem_singleton] at this
  exact one_ne (this.mpr rfl)
/-- An operation that only looks at which elements there are. -/
theorem sets {op : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}} (p : Prop → Prop → Prop) (h : ∀ a b x, x ∈ op a b ↔ p (x ∈ a) (x ∈ b)) : ¬ Binary.Rigid op :=
  not_rigid elements elements_elements (fun a b => by ext x; rw [mem_elements, h, h, mem_elements, mem_elements]) elements_ne
theorem parts {op : Set Bool → Set Bool → Set Bool} (p : Prop → Prop → Prop) (h : ∀ a b x, x ∈ op a b ↔ p (x ∈ a) (x ∈ b)) : ¬ Binary.Rigid op :=
  not_rigid (fun s => {x | (!x) ∈ s}) (fun s => by ext x; simp) (fun a b => by ext x; simp only [Set.mem_setOf_eq, h]) (a := {true}) fun e => by
    have := Set.ext_iff.mp e true; simp at this
end

end Odbas.Symmetries
