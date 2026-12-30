import Odbas.Basic

/-! The lattice M₃: three elements between a bottom and a top, none of which are comparable. -/

namespace Odbas

inductive Diamond | «0» | a | b | c | «1»
  deriving DecidableEq

namespace Diamond

private abbrev all : List Diamond := [.«0», .a, .b, .c, .«1»]
private theorem complete (x : Diamond) : x ∈ all := by cases x <;> decide
instance (p : Diamond → Prop) [DecidablePred p] : Decidable (∀ x, p x) := decForall all complete p
instance (p : Diamond → Prop) [DecidablePred p] : Decidable (∃ x, p x) := decExists all complete p

abbrev le (x y : Diamond) : Bool := x == y || x == .«0» || y == .«1»
/-- The greatest element that is below both. -/
def meet : Diamond → Diamond → Diamond
  | .«1», x | x, .«1» => x
  | x, y => if x = y then x else .«0»
/-- The least element that is above both. -/
def join : Diamond → Diamond → Diamond
  | .«0», x | x, .«0» => x
  | x, y => if x = y then x else .«1»

end Diamond
end Odbas
