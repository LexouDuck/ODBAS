(** Properties of an operation [op : S -> S -> S]: the "binary" kind.
    Same names and meanings as proofs/lean/Odbas/Binary.lean; add the others as needed. *)

Section Binary.
Context {S : Type} (op : S -> S -> S).

Definition Neutral (e : S) := forall a, op a e = a /\ op e a = a.

Definition Closed := forall a b, exists c, op a b = c.
Definition Unital := exists! e, forall a, op a e = a /\ op e a = a.
Definition LeftUnital := exists! e, forall a, op e a = a.
Definition RightUnital := exists! e, forall a, op a e = a.
Definition Inversible := exists e, Neutral e /\ forall a, exists b, op a b = e /\ op b a = e.
Definition LeftInversible := exists e, Neutral e /\ forall a, exists b, op b a = e.
Definition RightInversible := exists e, Neutral e /\ forall a, exists b, op a b = e.
Definition WeaklyInversible := exists e, ((forall a, op e a = a) \/ (forall a, op a e = a)) /\ forall a, exists b, op a b = e /\ op b a = e.
Definition LeftCancellative := forall a b c, op a b = op a c -> b = c.
Definition RightCancellative := forall a b c, op b a = op c a -> b = c.
Definition Associative := forall a b c, op (op a b) c = op a (op b c).
Definition Flexible := forall a b, op (op a b) a = op a (op b a).
Definition Commutative := forall a b, op a b = op b a.
Definition LeftInvolutory := forall a b, op a (op a b) = b.
Definition Semisymmetric := forall a b, op (op a b) a = b.
Definition Centerless := exists e, Neutral e /\ forall z, (forall a, op z a = op a z) -> z = e.
Definition Absorbant := exists z, forall a, op a z = z /\ op z a = z.
Definition LeftAbsorbant := exists z, forall a, op z a = z.
Definition RightAbsorbant := exists z, forall a, op a z = z.
Definition Idempotent := forall a, op a a = a.
Definition Conservative := forall a b, op a b = a \/ op a b = b.
Definition LeftRegular := forall a b, op (op a b) a = op a b.
Definition Unipotent := forall a b, op a a = op b b.
Definition LeftZeropotent := forall a b, op b (op a a) = op a a.
Definition RightZeropotent := forall a b, op (op a a) b = op a a.
Definition WellDefined := forall a b c d, a = c -> b = d -> op a b = op c d.
Definition LeftUnar := forall a b c, op a b = op a c.
Definition RightUnar := forall a b c, op b a = op c a.
Definition LeftZero := forall a b, op a b = a.
Definition RightZero := forall a b, op a b = b.
Definition LeftAutodistributive := forall a b c, op a (op b c) = op (op a b) (op a c).
Definition RightAutodistributive := forall a b c, op (op b c) a = op (op b a) (op c a).
Definition LeftAlternative := forall a b, op (op a a) b = op a (op a b).
Definition RightAlternative := forall a b, op (op b a) a = op b (op a a).
Definition Moufang := forall a b c, op a (op b (op a c)) = op (op (op a b) a) c.
Definition LeftSemimedial := forall a b c, op (op a a) (op b c) = op (op a b) (op a c).
Definition RightSemimedial := forall a b c, op (op b c) (op a a) = op (op b a) (op c a).
Definition Medial := forall a b c d, op (op a b) (op c d) = op (op a c) (op b d).
Definition JordanIdentity := forall a b, op (op a b) (op a a) = op a (op b (op a a)).
Definition Central := forall a b c, op (op a b) (op b c) = b.
Definition Regular := forall a, exists x, op (op a x) a = a.
Definition UniquelyRegular := forall a, exists! x, op (op a x) a = a /\ op (op x a) x = x.
Definition LeftDivisible := forall a b, exists! x, op x a = b.
Definition RightDivisible := forall a b, exists! y, op a y = b.

End Binary.
