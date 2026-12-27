From Coq Require Import Arith Lia.
From Odbas Require Import Binary.

Theorem associative : Associative Nat.mul.
Proof. intros a b c. symmetry. apply Nat.mul_assoc. Qed.

Theorem commutative : Commutative Nat.mul.
Proof. exact Nat.mul_comm. Qed.

Theorem absorbant : Absorbant Nat.mul.
Proof. exists 0. intro a. split; [apply Nat.mul_0_r | apply Nat.mul_0_l]. Qed.

Theorem left_cancellative : ~ LeftCancellative Nat.mul.
Proof. intro H. discriminate (H 0 0 1 eq_refl). Qed.
