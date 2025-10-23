import Mathlib.Tactic
import Mathlib.Data.Rat.Defs

def S : Type := Rat
def alternative_property (S : Type) (op : S → S → S) (a b : S) : Prop :=
  (op (op a b) b = op a (op b b)) ∧ (op b (op b a) = op (op b b) a)

def test0 (S : Type) (op : S → S → S)  (a b : S) : alternative_property S op a b := by
  apply And.intro
  { ring }
  { ring }

example : ∀ (a b : Rat), alternative_property Rat (fun x y => x*y)  a b  := by
  intro a b
  exact test0 Rat (fun x y => x*y) a b
