import Odbas.Basic

/-! Properties of an operation on any number of elements, `op : List S → S`: the `nary` kind.
They are about the lists that are not empty, `a₀, a₁, …, aₙ`: an empty sum is 0, but the intersection
of no sets at all is nothing one can use. -/

namespace Odbas.Nary
variable {S : Type u} (op : List S → S)

abbrev Closed : Prop := ∀ l, l ≠ [] → ∃ b, op l = b
abbrev WellDefined : Prop := ∀ l m, l = m → op l = op m
/-- Wherever `e` is added to a list, it changes nothing. -/
abbrev Neutral (e : S) : Prop :=
  (∀ a, op [a, e] = a ∧ op [e, a] = a) ∧ ∀ l m, l ++ m ≠ [] → op (l ++ e :: m) = op (l ++ m)
abbrev Unital : Prop := Unique fun e => Neutral op e
abbrev Inversible : Prop := ∃ e, Neutral op e ∧ ∀ a, ∃ b, op [a, b] = e ∧ op [b, a] = e
abbrev Cancellative : Prop := ∀ l m a b, op (l ++ a :: m) = op (l ++ b :: m) → a = b
abbrev Associative : Prop := ∀ l m k, m ≠ [] → op (l ++ op m :: k) = op (l ++ m ++ k)
abbrev Flexible : Prop := ∀ a b, op [op [a, b], a] = op [a, op [b, a]]
abbrev Commutative : Prop := ∀ l m : List S, l.Perm m → op l = op m
abbrev Anticommutative : Prop := ∃ e, Neutral op e ∧ ∀ a b, op [op [a, b], op [b, a]] = e
abbrev Absorbant : Prop := ∃ z, ∀ l, z ∈ l → op l = z
abbrev Idempotent : Prop := ∀ a n, op (List.replicate (n + 1) a) = a

end Odbas.Nary
