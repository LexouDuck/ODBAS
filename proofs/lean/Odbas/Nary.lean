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
/-- A part can be replaced with another one that has the same result. -/
abbrev Preassociative : Prop := ∀ l m n k, m ≠ [] → n ≠ [] → op m = op n → op (l ++ m ++ k) = op (l ++ n ++ k)
/-- Each element of a part can be replaced with the result for that part. -/
abbrev BarycentricallyAssociative : Prop :=
  ∀ l m k, m ≠ [] → op (l ++ List.replicate m.length (op m) ++ k) = op (l ++ m ++ k)
/-- The rows of a grid, then the columns. -/
abbrev Medial : Prop := ∀ (m n : Nat) (a : Fin (m + 1) → Fin (n + 1) → S),
  op (List.ofFn fun i => op (List.ofFn fun j => a i j)) = op (List.ofFn fun j => op (List.ofFn fun i => a i j))
abbrev Cyclic : Prop := ∀ a l, op (a :: l) = op (l ++ [a])
abbrev TotallySymmetric : Prop := ∀ l m, l ≠ [] → m ≠ [] → (∀ a, a ∈ l ↔ a ∈ m) → op l = op m
abbrev ReplicationInvariant : Prop := ∀ l n, l ≠ [] → op (List.replicate (n + 1) l).flatten = op l
abbrev Divisible : Prop := ∀ l m b, Unique fun x => op (l ++ x :: m) = b
abbrev Conservative : Prop := ∀ l, l ≠ [] → op l ∈ l
abbrev Conical : Prop := ∃ e, Neutral op e ∧ ∀ l, l ≠ [] → op l = e → ∀ a ∈ l, a = e
abbrev NearUnanimity : Prop :=
  ∀ a b m n, 2 ≤ m + n → op (List.replicate m a ++ b :: List.replicate n a) = a
abbrev Malcev : Prop := ∀ a b, op [a, a, b] = b ∧ op [b, a, a] = b
abbrev Flexible : Prop := ∀ a b, op [op [a, b], a] = op [a, op [b, a]]
abbrev Commutative : Prop := ∀ l m : List S, l.Perm m → op l = op m
abbrev Anticommutative : Prop := ∃ e, Neutral op e ∧ ∀ a b, op [op [a, b], op [b, a]] = e
abbrev Absorbant : Prop := ∃ z, ∀ l, z ∈ l → op l = z
abbrev Idempotent : Prop := ∀ a n, op (List.replicate (n + 1) a) = a

end Odbas.Nary
