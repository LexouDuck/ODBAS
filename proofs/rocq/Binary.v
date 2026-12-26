(** Properties of an operation [op : S -> S -> S]: the "binary" kind.
    Same names and meanings as proofs/lean/Odbas/Binary.lean; add the others as needed. *)

Section Binary.
Context {S : Type} (op : S -> S -> S).

Definition Unital := exists! e, forall a, op a e = a /\ op e a = a.
Definition Associative := forall a b c, op (op a b) c = op a (op b c).
Definition Commutative := forall a b, op a b = op b a.
Definition Idempotent := forall a, op a a = a.
Definition LeftCancellative := forall a b c, op a b = op a c -> b = c.
Definition RightCancellative := forall a b c, op b a = op c a -> b = c.
Definition Absorbant := exists z, forall a, op a z = z /\ op z a = z.

End Binary.
