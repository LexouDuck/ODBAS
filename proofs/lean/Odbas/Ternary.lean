import Odbas.Basic

/-! The digits of base 3, which also stand for false, undecided and true. -/

namespace Odbas

inductive Trit | «0» | «1» | «2»
  deriving DecidableEq

namespace Trit

private abbrev all : List Trit := [.«0», .«1», .«2»]
private theorem complete (x : Trit) : x ∈ all := by cases x <;> decide
instance (p : Trit → Prop) [DecidablePred p] : Decidable (∀ x, p x) := decForall all complete p
instance (p : Trit → Prop) [DecidablePred p] : Decidable (∃ x, p x) := decExists all complete p

/-- 2 − a. -/
def not : Trit → Trit
  | .«0» => .«2»
  | .«1» => .«1»
  | .«2» => .«0»
/-- The next one, and 0 after 2. -/
def cycle : Trit → Trit
  | .«0» => .«1»
  | .«1» => .«2»
  | .«2» => .«0»
def min : Trit → Trit → Trit
  | .«0», _ | _, .«0» => .«0»
  | .«1», _ | _, .«1» => .«1»
  | _, _ => .«2»
def max : Trit → Trit → Trit
  | .«2», _ | _, .«2» => .«2»
  | .«1», _ | _, .«1» => .«1»
  | _, _ => .«0»
/-- The crazy operation of Malbolge. -/
def crz : Trit → Trit → Trit
  | .«0», .«0» => .«1»
  | .«0», .«1» => .«1»
  | .«0», .«2» => .«2»
  | .«1», .«0» => .«0»
  | .«1», .«1» => .«0»
  | .«1», .«2» => .«2»
  | .«2», .«0» => .«0»
  | .«2», .«1» => .«2»
  | .«2», .«2» => .«1»
/-- The implication of Łukasiewicz: 2 − a + b, or 2 if that is more. -/
def imp : Trit → Trit → Trit
  | .«0», _ | _, .«2» | .«1», .«1» => .«2»
  | .«1», .«0» | .«2», .«1» => .«1»
  | .«2», .«0» => .«0»
abbrev iff (a b : Trit) : Trit := min (imp a b) (imp b a)
abbrev le (a b : Trit) : Bool := max a b == b

/-- The one that makes three equal or three different digits: −(a + b), modulo 3. -/
def third : Trit → Trit → Trit
  | .«0», .«0» | .«1», .«2» | .«2», .«1» => .«0»
  | .«0», .«2» | .«2», .«0» | .«1», .«1» => .«1»
  | .«0», .«1» | .«1», .«0» | .«2», .«2» => .«2»

/-! Modulo 3, without a carry. -/

def add : Trit → Trit → Trit
  | .«0», b => b
  | .«1», b => cycle b
  | .«2», b => cycle (cycle b)
/-- 1 when the sum is 3 or more. -/
def carry : Trit → Trit → Trit
  | .«1», .«2» | .«2», .«1» | .«2», .«2» => .«1»
  | _, _ => .«0»
def mul : Trit → Trit → Trit
  | .«0», _ | _, .«0» => .«0»
  | .«1», b => b
  | .«2», .«1» => .«2»
  | .«2», .«2» => .«1»
def sub (a b : Trit) : Trit := add a (mul .«2» b)

/-- One more than the maximum, and 0 after 2. -/
def webb (a b : Trit) : Trit := cycle (max a b)

/-- Adds what a and b lack to be true: a + b − 2, or 0 if that is less. -/
def strongAnd : Trit → Trit → Trit
  | .«2», b => b
  | a, .«2» => a
  | _, _ => .«0»
/-- a + b, or 2 if that is more. -/
def strongOr : Trit → Trit → Trit
  | .«0», b => b
  | a, .«0» => a
  | _, _ => .«2»

/-- The implication of Gödel: true if a is at most b, and b if not. -/
def godel (a b : Trit) : Trit := if le a b then .«2» else b

end Trit
end Odbas
