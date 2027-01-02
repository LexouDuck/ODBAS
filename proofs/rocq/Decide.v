(** What is about all booleans can be decided by trying them: [Proof. decide_all. Qed.] proves it, or that
    it is false. It goes through the statement: for a "forall", both booleans; for an "exists", the one that works. *)

Ltac decide_all :=
  lazymatch goal with
  | |- forall _ : bool, _ => intros []; decide_all
  | |- @ex bool _ => first [exists true; decide_all | exists false; decide_all]
  | |- _ = _ => solve [reflexivity]
  | |- _ /\ _ => split; decide_all
  | |- _ \/ _ => first [left; decide_all | right; decide_all]
  | |- False => fail
  | |- ?P -> _ => let H := fresh in intro H; first [decide_all | refute_all H]
  | |- _ => progress hnf; decide_all
  end
with refute_all H :=
  hnf in H;
  lazymatch type of H with
  | forall _ : bool, _ => let K := fresh in
      first [pose proof (H true) as K; refute_all K | pose proof (H false) as K; refute_all K]
  | @ex bool _ => let x := fresh in destruct H as [x H]; destruct x; refute_all H
  | _ = _ => discriminate H
  | _ /\ _ => let K := fresh in destruct H as [H K]; first [refute_all H | refute_all K]
  | _ \/ _ => destruct H as [H | H]; refute_all H
  | False => destruct H
  | ?P -> _ => let K := fresh in assert (K : P) by decide_all; specialize (H K); refute_all H
  end.
