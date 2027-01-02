import Odbas.Basic

/-! Belnap's logic with four truth values: what one was told may be true, false, both at once, when
several sources disagree, or neither, when nobody said anything. -/

namespace Odbas

inductive Belnap | T | B | N | F
  deriving DecidableEq

namespace Belnap

private abbrev all : List Belnap := [.T, .B, .N, .F]
private theorem complete (x : Belnap) : x ∈ all := by cases x <;> decide
instance (p : Belnap → Prop) [DecidablePred p] : Decidable (∀ x, p x) := decForall all complete p
instance (p : Belnap → Prop) [DecidablePred p] : Decidable (∃ x, p x) := decExists all complete p

/-- Being told that a is true is being told that ¬a is false. -/
def not : Belnap → Belnap
  | .T => .F
  | .F => .T
  | a => a
/-- Both for neither, and neither for both. -/
def conflation : Belnap → Belnap
  | .B => .N
  | .N => .B
  | a => a

/-! T is above B and N, which are above F. -/

def and : Belnap → Belnap → Belnap
  | .T, a | a, .T => a
  | .B, .B => .B
  | .N, .N => .N
  | _, _ => .F
def or : Belnap → Belnap → Belnap
  | .F, a | a, .F => a
  | .B, .B => .B
  | .N, .N => .N
  | _, _ => .T
abbrev nand (a b : Belnap) : Belnap := not (and a b)
abbrev nor (a b : Belnap) : Belnap := not (or a b)
abbrev imp (a b : Belnap) : Belnap := or (not a) b
abbrev iff (a b : Belnap) : Belnap := and (imp a b) (imp b a)
abbrev xor (a b : Belnap) : Belnap := not (iff a b)
def le (a b : Belnap) : Bool := and a b = a

/-! B is above T and F, which are above N. -/

/-- What both say. -/
def consensus : Belnap → Belnap → Belnap
  | .B, a | a, .B => a
  | .T, .T => .T
  | .F, .F => .F
  | _, _ => .N
/-- All that one of them says. -/
def gullibility : Belnap → Belnap → Belnap
  | .N, a | a, .N => a
  | .T, .T => .T
  | .F, .F => .F
  | _, _ => .B
/-- a says nothing that b does not. -/
def leKnown (a b : Belnap) : Bool := consensus a b = a

end Belnap
end Odbas
