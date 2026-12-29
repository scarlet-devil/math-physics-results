Require Import Base.
(* Normalized odd Matsubara frequencies x_i=2i+1.  M=(beta*T/pi)^2. *)
Definition mass : R := 1/1000.
Definition W (i:nat) := / (x i)^2.
Definition E (f:nat->R) i := mass / (x i * ((x i)^2 + f i + mass)).
Definition F (f:nat->R) i := x i * E f i.
Definition C (f:nat->R) i := 2 / x i - E f i.
Definition nn (f:nat->R) := forall i:nat, 0<=f i.
Definition near (f g:nat->R) (D:R) := forall i, Rabs (f i-g i)<=D.
Definition w3 i := W i / x i.
Lemma abb a b : -b <= a <= b -> Rabs a <= b.
Proof. intros; apply Rabs_le; lra. Qed.
Lemma abr a b : Rabs a <= b -> -b <= a <= b.
Proof. intros. pose proof (Rle_abs a); pose proof (Rle_abs (-a)); rewrite Rabs_Ropp in H1. lra. Qed.
Lemma absadd a b c d : Rabs a<=c -> Rabs b<=d -> Rabs(a+b)<=c+d.
Proof. intros. eapply Rle_trans; [apply Rabs_triang|lra]. Qed.
Lemma abssub a b c d : Rabs a<=c -> Rabs b<=d -> Rabs(a-b)<=c+d.
Proof. intros. unfold Rminus. apply absadd;[assumption|rewrite Rabs_Ropp; assumption]. Qed.
Lemma absmul a b c d : Rabs a<=c -> Rabs b<=d -> Rabs(a*b)<=c*d.
Proof. intros. rewrite Rabs_mult; apply Rmult_le_compat;try apply Rabs_pos;assumption. Qed.
Lemma nonabs a b : 0<=a<=b -> Rabs a <= b.
Proof. intros. rewrite Rabs_right; lra. Qed.
Lemma sm_bd n (f:nat->R) b : (forall i,(i<n)%nat -> Rabs(f i)<=b) -> Rabs(sm n f)<=INR n*b.
Proof. intros. eapply Rle_trans; [apply sm_abs|]. rewrite <- sm_const. apply sm_le; exact H. Qed.
Lemma sm_w n (f:nat->R) b : 0<=b -> (forall i,(i<n)%nat -> Rabs(f i)<=b*W i) ->
  Rabs(sm n f)<=b*sm n W.
Proof. intros. eapply Rle_trans; [apply sm_abs|]. rewrite <- sm_mul. apply sm_le; exact H0. Qed.
Lemma wp i : 0<W i.
Proof. unfold W. apply Rinv_0_lt_compat. pose proof (x_ge i); nra. Qed.
Lemma xp i : 0<x i. Proof. pose proof (x_ge i). lra. Qed.
Lemma weq i : W i * (x i)^2 = 1.
Proof. unfold W; pose proof (xp i). field; lra. Qed.
Lemma w3eq i : x i * w3 i = W i.
Proof. unfold w3. pose proof (xp i). field; lra. Qed.
Lemma w3p i : 0<w3 i.
Proof. pose proof (w3eq i). pose proof (xp i);pose proof (wp i). nra. Qed.
Lemma w3w i : w3 i <= W i.
Proof. pose proof (w3eq i). pose proof (x_ge i);pose proof (w3p i). nra. Qed.
Lemma sumW n : sm n W <= 2.
Proof.
  assert (H: sm n W <= sm n (fun i=> 2/INR(S i)-2/INR(S (S i)))).
  { apply sm_le. intros. unfold W,x. rewrite !S_INR. pose proof (pos_INR i).
    apply (Rmult_le_reg_r ((2*INR i+1)^2*(INR i+1)*(INR i+1+1))).
    { repeat apply Rmult_lt_0_compat; nra. }
    field_simplify; nra. }
  rewrite (sm_unit n (fun i=>2/INR (S i))) in H.
  change (sm n W <= 2/1 - 2 / INR(S n)) in H.
  assert (0 < 2 / INR (S n)) by (apply Rdiv_lt_0_compat;[lra|apply lt_0_INR; lia]).
  lra.
Qed.
Lemma sum3 n : sm n (fun i=>w3 (S i)) <= 1/16.
Proof.
  assert (H:sm n (fun i=>w3 (S i)) <=
    sm n (fun i=>1/(16*INR(S i)^2)-1/(16*INR(S(S i))^2))).
  { apply sm_le. intros. unfold w3,W,x. rewrite !S_INR. pose proof (pos_INR i).
    set (t:=INR i+1). change (1 <= t) in * || idtac.
    assert (Ht:1<=t) by (unfold t; lra).
    apply (Rmult_le_reg_r (16*t^2*(t+1)^2*(2*t+1)^3)).
    { repeat apply Rmult_lt_0_compat; nra. }
    field_simplify; nra. }
  rewrite (sm_unit n (fun i=>1/(16*INR(S i)^2))) in H.
  assert (0 < 1/(16*INR(S n)^2)).
  { apply Rdiv_lt_0_compat; [lra|]. pose proof (lt_0_INR (S n) (Nat.lt_0_succ n)); nra. }
  change (sm n (fun i=>w3(S i))<=1/(16*1^2)-1/(16*INR(S n)^2)) in H. lra.
Qed.

