From Coq Require Import Arith Lia.
From Odbas Require Import Binary.

Theorem associative : Associative Nat.add.
Proof. intros a b c. symmetry. apply Nat.add_assoc. Qed.

Theorem commutative : Commutative Nat.add.
Proof. exact Nat.add_comm. Qed.

Theorem unital : Unital Nat.add.
Proof.
  exists 0. split.
  - intro a. split; [apply Nat.add_0_r | apply Nat.add_0_l].
  - intros e H. destruct (H 0) as [_ H0]. rewrite <- (Nat.add_0_r e). symmetry. exact H0.
Qed.

Theorem idempotent : ~ Idempotent Nat.add.
Proof. intro H. discriminate (H 1). Qed.

Theorem left_cancellative : LeftCancellative Nat.add.
Proof. intros a b c H. lia. Qed.
