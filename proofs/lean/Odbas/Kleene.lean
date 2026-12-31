import Odbas.Basic

/-! Kleene's logic with three truth values: true, false, and unknown. A result is known as soon as it
is the same whatever the unknown values are. -/

namespace Odbas

inductive Kleene | T | U | F
  deriving DecidableEq

namespace Kleene

private abbrev all : List Kleene := [.T, .U, .F]
private theorem complete (x : Kleene) : x ∈ all := by cases x <;> decide
instance (p : Kleene → Prop) [DecidablePred p] : Decidable (∀ x, p x) := decForall all complete p
instance (p : Kleene → Prop) [DecidablePred p] : Decidable (∃ x, p x) := decExists all complete p

def not : Kleene → Kleene
  | .T => .F
  | .U => .U
  | .F => .T
def and : Kleene → Kleene → Kleene
  | .F, _ | _, .F => .F
  | .T, .T => .T
  | _, _ => .U
def or : Kleene → Kleene → Kleene
  | .T, _ | _, .T => .T
  | .F, .F => .F
  | _, _ => .U
abbrev nand (a b : Kleene) : Kleene := not (and a b)
abbrev nor (a b : Kleene) : Kleene := not (or a b)
abbrev imp (a b : Kleene) : Kleene := or (not a) b
abbrev iff (a b : Kleene) : Kleene := and (imp a b) (imp b a)
abbrev xor (a b : Kleene) : Kleene := not (iff a b)
/-- False, then unknown, then true. -/
def le : Kleene → Kleene → Bool
  | .F, _ | _, .T | .U, .U => true
  | _, _ => false

/-- The first of the two that is known. -/
def coalesce : Kleene → Kleene → Kleene
  | .U, b => b
  | a, _ => a

/-- What a program finds when it stops at the first a that settles the result, and gets stuck on an
unknown one. -/
def andThen : Kleene → Kleene → Kleene
  | .T, b => b
  | a, _ => a
def orElse : Kleene → Kleene → Kleene
  | .F, b => b
  | a, _ => a

/-- Nothing is known as soon as one of the two is not. -/
def andWeak : Kleene → Kleene → Kleene
  | .U, _ | _, .U => .U
  | .T, .T => .T
  | _, _ => .F
def orWeak : Kleene → Kleene → Kleene
  | .U, _ | _, .U => .U
  | .F, .F => .F
  | _, _ => .T

/-- What both agree on. -/
def consensus : Kleene → Kleene → Kleene
  | .T, .T => .T
  | .F, .F => .F
  | _, _ => .U
/-- a says nothing that b does not. -/
def leKnown : Kleene → Kleene → Bool
  | .U, _ | .T, .T | .F, .F => true
  | _, _ => false

/-! Questions about how much is known, that always have an answer. -/

def isKnown : Kleene → Kleene
  | .U => .F
  | _ => .T
def certain : Kleene → Kleene
  | .T => .T
  | _ => .F
def possible : Kleene → Kleene
  | .F => .F
  | _ => .T

end Kleene
end Odbas
