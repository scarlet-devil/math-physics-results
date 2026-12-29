Require Import Free Model.
Open Scope R_scope.

Local Lemma fb_reverse n (f:nat -> R) :
 sm n (fun i=>f (n-1-i)%nat) = sm n f.
Proof.
 induction n; [reflexivity|].
 rewrite sm_head. replace (S n-1-0)%nat with n by lia.
 change (f n + sm n (fun i => f (S n - 1 - S i)%nat) = sm n f + f n).
 rewrite Rplus_comm. f_equal. rewrite <- IHn. apply sm_ext.
 intros i Hi. f_equal. lia.
Qed.

Local Definition fb_prefix (f:nat->R) n := sm n (fun i=>f (S i)).
Local Lemma fb_dist m n (f:nat->R) : (n<m)%nat ->
 sm m (fun i=>f (ndist n i)) =
 fb_prefix f n + (f O + fb_prefix f (m-1-n)%nat).
Proof.
 intro Hn. replace m with (n+S(m-1-n))%nat at 1 by lia.
 rewrite sm_split, sm_head. unfold fb_prefix.
 f_equal.
 - rewrite <- (fb_reverse n (fun i=>f (S i))).
   apply sm_ext. intros i Hi. unfold ndist. f_equal. lia.
 - f_equal.
   + unfold ndist. f_equal. lia.
   + apply sm_ext. intros i Hi. unfold ndist. f_equal. lia.
Qed.
Local Lemma fb_act m n (f:nat->R) : (n<m)%nat ->
 act m (fun _=>1) f n = f O + fb_prefix f (m-1-n)%nat + fb_prefix f (m+n)%nat.
Proof.
 intro Hn. unfold act. rewrite sm_mul, Rmult_1_l, sm_add, fb_dist by lia.
 unfold fb_prefix. replace (m+n)%nat with (n+m)%nat by lia.
 rewrite sm_split. assert (H : sm m (fun i => f (n+i+1)%nat) =
                               sm m (fun i => f (S (n+i)))).
 { apply sm_ext. intros i Hi. f_equal. lia. }
 rewrite H. ring.
Qed.

Local Lemma fb_tail m j : (j<=2*m)%nat ->
 tail m j = fb_prefix (q0 m) (2*m)%nat - fb_prefix (q0 m) j.
Proof.
 induction j; intro Hj.
 - unfold fb_prefix, tail. rewrite Rminus_0_r. reflexivity.
 - pose proof (tail_step m j ltac:(lia)).
   specialize (IHj ltac:(lia)).
   change (tail m (S j) = fb_prefix (q0 m) (2*m)%nat -
                (fb_prefix (q0 m) j + q0 m (S j))). lra.
Qed.

(* Rather than extend to an infinite lattice, compute the positive
   mass S(m) exactly.  Swapping the finite sums exhibits its increment
   as the difference of two consecutive ordinary harmonic numbers
   multiplied by B(m). *)
Local Definition fb_h k := 1 / INR (S k).
Local Definition fb_H n := sm n fb_h.
Local Definition fb_row m i := B i * (fb_H (m+i) - fb_H (m-1-i)).
Local Lemma fb_before n a (f:nat -> R) : (a<=n)%nat ->
 sm n (fun k=> if lt_dec k a then f k else 0) = sm a f.
Proof.
 intro H. replace n with (a+(n-a))%nat by lia. rewrite sm_split.
 transitivity (sm a f + sm (n-a) (fun _=>0)).
 - f_equal; apply sm_ext; intros i Hi; destruct (lt_dec _ _); [reflexivity|lia|lia|reflexivity].
 - rewrite sm_const. ring.
Qed.

Local Lemma fb_rows m :
 fb_prefix (q0 m) (2*m) = sm m (fb_row m).
Proof.
 unfold fb_prefix.
 transitivity (sm (2*m) (fun k=>sm m (fun i=>fb_h k * fg m (S k) i))).
 - apply sm_ext. intros k Hk. rewrite sm_mul. unfold q0, fpart, fb_h, Rdiv. ring.
 - rewrite (sm_swap (2*m) m (fun k i=>fb_h k * fg m (S k) i)).
   apply sm_ext. intros i Hi. unfold fb_row.
   transitivity (sm (2*m) (fun k=> B i *
     ((if lt_dec k (m+i) then fb_h k else 0) -
      (if lt_dec k (m-1-i) then fb_h k else 0)))).
   + apply sm_ext. intros k Hk. unfold fg, B.
     destruct (lt_dec k (m+i)),(lt_dec k (m-1-i)),(le_dec m (S k+i));
     try destruct (le_dec (S k) (m+i)); first [lia|ring].
   + rewrite sm_mul, sm_sub, !fb_before by lia. reflexivity.
Qed.

Local Lemma fb_diff m i : (i<m)%nat ->
 fb_row (S m) i - fb_row m i = - B m * (fb_h (m+i) + fb_h (m-1-i)).
Proof.
 intro Hi. unfold fb_row.
 replace (S m-1-i)%nat with (S (m-1-i)) by lia.
 change (B i * ((fb_H (m+i) + fb_h (m+i)) -
                 (fb_H (m-1-i) + fb_h (m-1-i))) -
         B i * (fb_H (m+i) - fb_H (m-1-i)) =
         - B m * (fb_h (m+i) + fb_h (m-1-i))).
 unfold B, x, fb_h. rewrite !S_INR, plus_INR, !minus_INR by lia.
 change (INR 1) with 1.
 apply lt_INR in Hi. pose proof (pos_INR i). field. repeat split; lra.
Qed.
Local Lemma fb_increment m :
 sm (S m) (fb_row (S m)) - sm m (fb_row m) = 1/(x m)^2.
Proof.
 change (sm m (fb_row (S m)) + fb_row (S m) m - sm m (fb_row m) = 1/(x m)^2).
 replace (sm m (fb_row (S m)) + fb_row (S m) m - sm m (fb_row m))
    with ((sm m (fb_row (S m)) - sm m (fb_row m)) + fb_row (S m) m) by ring.
 rewrite <- sm_sub.
 erewrite sm_ext with (g:=fun i=> - B m * (fb_h (m+i) + fb_h (m-1-i)))
   by (intros; apply fb_diff; assumption).
 rewrite sm_mul, sm_add, fb_reverse. rewrite Rplus_comm, (Rplus_comm (sm m _)).
 rewrite <- sm_split. unfold fb_row.
 replace (S m-1-m)%nat with O by lia.
 change (B m * ((sm (m+m) fb_h + fb_h (m+m)) - 0) +
          - B m * sm (m+m) fb_h = 1/(x m)^2).
 replace (fb_h (m+m)) with (B m).
 - unfold B. pose proof (x_ge m). field; lra.
 - unfold fb_h, B, x. rewrite S_INR, plus_INR.
   replace (INR m + INR m + 1) with (2 * INR m + 1) by ring. reflexivity.
Qed.

Lemma free_mass m :
 q0 m O + 2 * sm (2*m) (fun k=>q0 m (S k)) = 0.
Proof.
 change (-2 * sm m (fun i=>1/(x i)^2) + 2 * fb_prefix (q0 m) (2*m) = 0).
 rewrite fb_rows. induction m.
 - simpl;ring.
 - pose proof (fb_increment m).
   change (-2 * (sm m (fun i=>1/(x i)^2) + 1/(x m)^2) +
             2 * sm (S m) (fb_row (S m)) = 0). lra.
Qed.
Lemma free_bridge m n : (n<m)%nat ->
 -act m (fun _=>1) (q0 m) n = tail m (m-1-n)%nat + tail m (m+n)%nat.
Proof.
 intro Hn. rewrite fb_act, !fb_tail by lia.
 pose proof (free_mass m) as H. unfold fb_prefix. lra.
Qed.
