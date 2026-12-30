import Odbas.Basic

/-! The Klein four-group. -/

namespace Odbas

inductive Klein | e | a | b | c
  deriving DecidableEq

private abbrev all : List Klein := [.e, .a, .b, .c]
private theorem complete (x : Klein) : x ∈ all := by cases x <;> decide
instance (p : Klein → Prop) [DecidablePred p] : Decidable (∀ x, p x) := decForall all complete p
instance (p : Klein → Prop) [DecidablePred p] : Decidable (∃ x, p x) := decExists all complete p

/-- Twice the same goes back to `e`, and two different ones, not counting `e`, give the third. -/
def Klein.op : Klein → Klein → Klein
  | .e, x | x, .e => x
  | .a, .a | .b, .b | .c, .c => .e
  | .a, .b | .b, .a => .c
  | .a, .c | .c, .a => .b
  | .b, .c | .c, .b => .a

end Odbas
