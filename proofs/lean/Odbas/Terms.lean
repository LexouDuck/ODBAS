import Odbas.Binary
import Odbas.Ternary

/-! Which operations can make all functions, when they are combined with themselves: those that are functionally
complete, like NAND on true and false. -/

namespace Odbas.Terms
open Binary
variable {S : Type u} {op : S → S → S}

/-! ### When they cannot -/

/-- Some elements that never give any other. -/
theorem not_complete (P : S → Prop) {z b : S} (hz : P z) (closed : ∀ a b, P a → P b → P (op a b)) (hb : ¬ P b) :
    ¬ FunctionallyComplete op := fun h => by
  have all : ∀ F, Built op (n := 1) F → P (F fun _ => z) := fun F k => by
    induction k with
    | «variable» i => exact hz
    | both _ _ p q => exact closed _ _ p q
  exact hb (all _ (h 0 fun _ => b))
/-- An element that only gives itself. -/
theorem not_complete_of {z b : S} (h : op z z = z) (n : b ≠ z) : ¬ FunctionallyComplete op :=
  not_complete (· = z) rfl (by rintro _ _ rfl rfl; exact h) n
/-- The functions of one variable are all among some others. -/
theorem not_complete_unary (P : (S → S) → Prop) (one : P id) (closed : ∀ f g, P f → P g → P fun x => op (f x) (g x)) {f : S → S}
    (n : ¬ P f) : ¬ FunctionallyComplete op := fun h => by
  have all : ∀ F, Built op (n := 1) F → P fun x => F fun _ => x := fun F k => by
    induction k with
    | «variable» i => exact one
    | both _ _ p q => exact closed _ _ p q
  exact n (all _ (h 0 fun x => f (x 0)))

/-! ### When they can -/

/-- Functions in the place of the variables. -/
theorem subst {k m : Nat} {h : (Fin k → S) → S} (b : Built op h) (g : Fin k → (Fin m → S) → S) (bg : ∀ i, Built op (g i)) :
    Built op fun x => h fun i => g i x := by
  induction b with
  | «variable» i => exact bg i
  | both _ _ p q => exact .both p q
/-- It is enough to make the constants, and to choose between two values by testing a third. -/
theorem complete [DecidableEq S] (all : List S) (everything : ∀ x, x ∈ all) (const : ∀ c : S, Built op (n := 1) fun _ => c)
    (test : ∀ a, Built op (n := 3) fun x => if x 0 = a then x 1 else x 2) : FunctionallyComplete op := by
  have constant {n : Nat} (c : S) : Built op (n := n + 1) fun _ => c := subst (const c) (fun _ x => x 0) fun _ => .variable 0
  -- one function for each value of a variable
  have pick {n : Nat} (i : Fin (n + 1)) (g : S → (Fin (n + 1) → S) → S) (bg : ∀ a, Built op (g a)) :
      Built op fun x => g (x i) x := by
    have some : ∀ l : List S, ∃ h, Built op h ∧ ∀ x : Fin (n + 1) → S, x i ∈ l → h x = g (x i) x := fun l => by
      induction l with
      | nil => exact ⟨_, .variable i, fun _ h => nomatch h⟩
      | cons a l ih =>
        obtain ⟨h, bh, e⟩ := ih
        refine ⟨_, subst (test a) (fun j => match j with | 0 => fun x => x i | 1 => g a | 2 => h) fun j => ?_, fun x m => ?_⟩
        · match j with
          | 0 => exact .variable i
          | 1 => exact bg a
          | 2 => exact bh
        · show (if x i = a then g a x else h x) = _
          split
          · next k => rw [k]
          · next k => exact e x ((List.mem_cons.mp m).resolve_left k)
    obtain ⟨h, bh, e⟩ := some all
    have : h = fun x => g (x i) x := funext fun x => e x (everything _)
    exact this ▸ bh
  intro n
  induction n with
  | zero =>
    intro f
    have := pick (n := 0) 0 (fun a _ => f fun _ => a) fun a => constant _
    have e : f = fun x : Fin 1 → S => f fun _ => x 0 := funext fun x => congrArg f (funext fun i => by
      rw [show i = (0 : Fin 1) from Fin.ext (by have := i.2; simp only [Fin.val_zero]; omega)])
    rw [e]; exact this
  | succ n ih =>
    intro f
    let part (a : S) (y : Fin (n + 1) → S) : S := f fun j => if h : j.1 < n + 1 then y ⟨j.1, h⟩ else a
    have := pick (Fin.last (n + 1)) (fun a x => part a fun j => x j.castSucc) fun a =>
      subst (ih (part a)) (fun j x => x j.castSucc) fun j => .variable _
    have e : f = fun x => part (x (Fin.last (n + 1))) fun j => x j.castSucc := funext fun x => congrArg f (funext fun j => by
      split
      · rfl
      · next h => exact congrArg x (Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)))
    rw [e]; exact this

/-! ### NAND and NOR -/

theorem nand : FunctionallyComplete (S := Bool) fun a b => !(a && b) := by
  have t : Built (n := 1) (fun a b => !(a && b)) fun _ => true := by
    have : (fun _ => true) = fun x : Fin 1 → Bool => !(x 0 && !(x 0 && x 0)) := funext fun x => by cases x 0 <;> rfl
    rw [this]; exact .both (.variable 0) (.both (.variable 0) (.variable 0))
  refine complete [false, true] (fun x => by cases x <;> decide) (fun c => ?_) fun a => ?_
  · cases c
    · exact .both t t
    · exact t
  · have : (fun x : Fin 3 → Bool => if x 0 = true then x 1 else x 2) = fun x => !(!(x 0 && x 1) && !(!(x 0 && x 0) && x 2)) :=
      funext fun x => by cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
    have h : Built (fun a b => !(a && b)) fun x : Fin 3 → Bool => if x 0 = true then x 1 else x 2 := by
      rw [this]; exact .both (.both (.variable 0) (.variable 1)) (.both (.both (.variable 0) (.variable 0)) (.variable 2))
    cases a
    · have k := subst h (fun j (x : Fin 3 → Bool) => x (match j with | 0 => 0 | 1 => 2 | 2 => 1)) fun _ => .variable _
      have e : (fun x : Fin 3 → Bool => if x 0 = false then x 1 else x 2) = fun x => if x 0 = true then x 2 else x 1 :=
        funext fun x => by cases x 0 <;> rfl
      rw [e]; exact k
    · exact h
/-- NOR is NAND, with true and false swapped. -/
theorem nor : FunctionallyComplete (S := Bool) fun a b => !(a || b) := fun n f => by
  have h := nand n fun x => !(f fun i => !(x i))
  have swap : ∀ g : (Fin (n + 1) → Bool) → Bool, Built (fun a b => !(a && b)) g → Built (fun a b => !(a || b)) fun x => !(g fun i => !(x i)) := fun g k => by
    induction k with
    | «variable» i =>
      have : (fun x : Fin (n + 1) → Bool => !!(x i)) = fun x => x i := funext fun x => Bool.not_not _
      rw [this]; exact .variable i
    | @both f g _ _ p q =>
      have : (fun x : Fin (n + 1) → Bool => !!(f (fun i => !(x i)) && g fun i => !(x i))) =
          fun x => !((!(f fun i => !(x i))) || !(g fun i => !(x i))) := funext fun x => by
        cases f (fun i => !(x i)) <;> cases g (fun i => !(x i)) <;> rfl
      rw [this]; exact .both p q
  have k := swap _ h
  have : f = fun x => !!(f fun i => !!(x i)) := funext fun x => by simp only [Bool.not_not]
  rw [this]; exact k

/-! ### Webb's function, on three values -/

open Trit in
theorem webb : FunctionallyComplete Trit.webb := by
  let tab (p q r : Trit) : Trit → Trit | .«0» => p | .«1» => q | .«2» => r
  have unary {a b c d e f : Trit} (p q r : Trit) (h : Built Trit.webb (n := 1) fun x => tab a b c (x 0)) (k : Built Trit.webb (n := 1) fun x => tab d e f (x 0))
      (s : ∀ t, tab p q r t = Trit.webb (tab a b c t) (tab d e f t)) : Built Trit.webb (n := 1) fun x => tab p q r (x 0) := by
    have : (fun x : Fin 1 → Trit => tab p q r (x 0)) = fun x => Trit.webb (tab a b c (x 0)) (tab d e f (x 0)) := funext fun x => s _
    rw [this]; exact .both h k
  have start : Built Trit.webb (n := 1) fun x => tab .«0» .«1» .«2» (x 0) := by
    have : (fun x : Fin 1 → Trit => tab .«0» .«1» .«2» (x 0)) = fun x => x 0 := funext fun x => by cases x 0 <;> rfl
    rw [this]; exact .variable 0
  have f120 := unary .«1» .«2» .«0» start start (by decide)
  have back := unary .«2» .«0» .«1» f120 f120 (by decide)
  have is0 := unary .«2» .«0» .«0» f120 start (by decide)
  have is1 := unary .«0» .«2» .«0» is0 start (by decide)
  have f100 := unary .«1» .«0» .«0» is1 start (by decide)
  have is2 := unary .«0» .«0» .«2» back f120 (by decide)
  have opposite := unary .«2» .«1» .«0» f100 is2 (by decide)
  have f001 := unary .«0» .«0» .«1» is0 f120 (by decide)
  have not1 := unary .«2» .«0» .«2» f001 f120 (by decide)
  have zeros := unary .«0» .«0» .«0» not1 f120 (by decide)
  have ones := unary .«1» .«1» .«1» zeros zeros (by decide)
  have f011 := unary .«0» .«1» .«1» is0 is0 (by decide)
  have twos := unary .«2» .«2» .«2» f100 f011 (by decide)
  have not0 := unary .«0» .«2» .«2» f011 is0 (by decide)
  have not2 := unary .«2» .«2» .«0» f100 start (by decide)
  have apply {n : Nat} {p q r : Trit} {g : (Fin n → Trit) → Trit} (h : Built Trit.webb (n := 1) fun x => tab p q r (x 0)) (k : Built Trit.webb g) :
      Built Trit.webb fun x => tab p q r (g x) := subst h (fun _ => g) fun _ => k
  have max {n : Nat} {f g : (Fin n → Trit) → Trit} (h : Built Trit.webb f) (k : Built Trit.webb g) : Built Trit.webb fun x => Trit.max (f x) (g x) := by
    have : (fun x => Trit.max (f x) (g x)) = fun x => tab .«2» .«0» .«1» (Trit.webb (f x) (g x)) := funext fun x => by
      generalize f x = a; generalize g x = b; cases a <;> cases b <;> rfl
    rw [this]; exact apply back (.both h k)
  have min {n : Nat} {f g : (Fin n → Trit) → Trit} (h : Built Trit.webb f) (k : Built Trit.webb g) : Built Trit.webb fun x => Trit.min (f x) (g x) := by
    have : (fun x => Trit.min (f x) (g x)) = fun x => tab .«2» .«1» .«0» (Trit.max (tab .«2» .«1» .«0» (f x)) (tab .«2» .«1» .«0» (g x))) := funext fun x => by
      generalize f x = a; generalize g x = b; cases a <;> cases b <;> rfl
    rw [this]; exact apply opposite (max (apply opposite h) (apply opposite k))
  refine complete [.«0», .«1», .«2»] (fun x => by cases x <;> decide) (fun c => ?_) fun a => ?_
  · have all (c : Trit) : (fun _ : Fin 1 → Trit => c) = fun x => tab c c c (x 0) := funext fun x => by cases x 0 <;> rfl
    rw [all]; cases c
    · exact zeros
    · exact ones
    · exact twos
  · have choose (p q r p' q' r' : Trit) (h : Built Trit.webb (n := 1) fun x => tab p q r (x 0)) (k : Built Trit.webb (n := 1) fun x => tab p' q' r' (x 0))
        (e : ∀ x u v, (if x = a then u else v) = Trit.max (Trit.min (tab p q r x) u) (Trit.min (tab p' q' r' x) v)) :
        Built Trit.webb (n := 3) fun x => if x 0 = a then x 1 else x 2 := by
      have : (fun x : Fin 3 → Trit => if x 0 = a then x 1 else x 2) = fun x =>
          Trit.max (Trit.min (tab p q r (x 0)) (x 1)) (Trit.min (tab p' q' r' (x 0)) (x 2)) := funext fun x => e _ _ _
      rw [this]; exact max (min (apply h (.variable 0)) (.variable 1)) (min (apply k (.variable 0)) (.variable 2))
    cases a
    · exact choose _ _ _ _ _ _ is0 not0 (by decide)
    · exact choose _ _ _ _ _ _ is1 not1 (by decide)
    · exact choose _ _ _ _ _ _ is2 not2 (by decide)

end Odbas.Terms
