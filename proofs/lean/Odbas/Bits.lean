import Mathlib.Data.Fintype.Pi
import Mathlib.Order.BooleanAlgebra.Basic
import Odbas.Operations

/-! Rows of n bits. An operation does to each bit what it does to a single one. -/

namespace Odbas

/-- Which of `0`, `1`, …, `n − 1` have the bit that is true. -/
abbrev Bits (n : ℕ) : Type := Fin n → _root_.Bool

namespace Bits
variable {n : ℕ}

/-- `f`, for each bit of `a` and the one at the same place in `b`. -/
def each (f : _root_.Bool → _root_.Bool → _root_.Bool) (a b : Bits n) : Bits n := fun i => f (a i) (b i)
def not (a : Bits n) : Bits n := fun i => !a i
/-- Each bit of `a` is false, or true in `b` too. -/
def le (a b : Bits n) : Prop := ∀ i, a i = true → b i = true

instance (a b : Bits n) : Decidable (le a b) := inferInstanceAs (Decidable (∀ _, _))

end Bits
end Odbas
