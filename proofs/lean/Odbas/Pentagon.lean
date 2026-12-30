import Odbas.Basic

/-! The lattice N₅: between a bottom and a top, a is below b, and c is comparable with neither. -/

namespace Odbas

inductive Pentagon | «0» | a | b | c | «1»
  deriving DecidableEq

namespace Pentagon

private abbrev all : List Pentagon := [.«0», .a, .b, .c, .«1»]
private theorem complete (x : Pentagon) : x ∈ all := by cases x <;> decide
instance (p : Pentagon → Prop) [DecidablePred p] : Decidable (∀ x, p x) := decForall all complete p
instance (p : Pentagon → Prop) [DecidablePred p] : Decidable (∃ x, p x) := decExists all complete p

abbrev le (x y : Pentagon) : Bool := x == y || x == .«0» || y == .«1» || (x == .a && y == .b)
/-- The greatest element that is below both. -/
def meet : Pentagon → Pentagon → Pentagon
  | .«1», x | x, .«1» => x
  | .a, .b | .b, .a => .a
  | x, y => if x = y then x else .«0»
/-- The least element that is above both. -/
def join : Pentagon → Pentagon → Pentagon
  | .«0», x | x, .«0» => x
  | .a, .b | .b, .a => .b
  | x, y => if x = y then x else .«1»

end Pentagon
end Odbas
