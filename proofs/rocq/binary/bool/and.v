From Odbas Require Import Binary.

Theorem associative : Associative andb.
Proof. intros [] [] []; reflexivity. Qed.

Theorem commutative : Commutative andb.
Proof. intros [] []; reflexivity. Qed.

Theorem idempotent : Idempotent andb.
Proof. intros []; reflexivity. Qed.

Theorem left_cancellative : ~ LeftCancellative andb.
Proof. intro H. discriminate (H false true false eq_refl). Qed.
