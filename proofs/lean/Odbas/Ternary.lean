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

end Trit
end Odbas
