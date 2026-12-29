Require Import Base.
Open Scope R_scope.

(* Positive half of the harmonic convolution.  The two inequalities
   select exactly |m-l| <= i, including the zero tail at l >= 2m. *)
Definition fg (m l i : nat) : R :=
  if le_dec m (l+i) then
    if le_dec l (m+i) then 1/x i else 0
  else 0.
Definition fpart (m l : nat) := sm m (fg m l).
Definition q0 (m l : nat) : R :=
  match l with
  | O => -2 * sm m (fun i => 1 / (x i)^2)
  | S _ => fpart m l / INR l
  end.
Definition tail (m j : nat) :=
  sm (2*m) (fun k => if le_dec j k then q0 m (S k) else 0).

Local Lemma fdiv_le a b c : 0 < b -> a <= c*b -> a/b <= c.
Proof. intros H K. apply Rmult_le_reg_r with b; [exact H|].
 replace (a / b * b) with a by (field; lra). exact K. Qed.
Local Lemma fle_div a b c : 0 < c -> a*c <= b -> a <= b/c.
Proof. intros H K. apply Rmult_le_reg_r with c; [exact H|].
 replace (b / c * c) with b by (field; lra). exact K. Qed.
Local Lemma finv i : 0 <= 1/x i <= 1.
Proof. pose proof (x_ge i). split; [apply fle_div|apply fdiv_le]; lra. Qed.

Local Lemma fstep n a c : (a<=n)%nat ->
 sm n (fun k => if le_dec a k then c else 0) = (INR n - INR a)*c.
Proof.
 intro H. replace n with (a + (n-a))%nat by lia.
 rewrite sm_split.
 transitivity (sm a (fun _=>0) + sm (n-a) (fun _=>c)).
 - f_equal; apply sm_ext; intros i Hi; destruct (le_dec _ _); first [lia | reflexivity].
 - rewrite !sm_const, plus_INR. ring.
Qed.
Local Lemma fband n a b c (f:nat->R) : (a<=b<=n)%nat ->
 (forall k, (k<n)%nat -> (a<=k<b)%nat -> f k = c) ->
 (forall k, (k<n)%nat -> ~ (a<=k<b)%nat -> f k = 0) ->
 sm n f = (INR b - INR a)*c.
Proof.
 intros Hab H1 H0.
 transitivity (sm n (fun k => (if le_dec a k then c else 0) -
                             (if le_dec b k then c else 0))).
 - apply sm_ext. intros k Hk. destruct (le_dec a k), (le_dec b k);
   first [lia | rewrite H1 by lia; ring | rewrite H0 by lia; ring].
 - rewrite sm_sub, !fstep by lia. ring.
Qed.
Lemma tail_step m j : (j < 2*m)%nat ->
 tail m j - tail m (S j) = q0 m (S j).
Proof.
 intro Hj. unfold tail. rewrite <- sm_sub.
 erewrite fband with (a:=j) (b:=S j) (c:=q0 m (S j)).
 - rewrite S_INR. ring.
 - lia.
 - intros k Hk He. replace k with j by lia.
   destruct (le_dec j j), (le_dec (S j) j); first [lia | ring].
 - intros k Hk He. destruct (le_dec j k), (le_dec (S j) k); first [lia | ring].
Qed.

Local Lemma fg_pos m l i : 0 <= fg m l i.
Proof. unfold fg. pose proof (finv i). destruct (le_dec _ _);
 [destruct (le_dec _ _)|]; lra. Qed.
Local Lemma fpart_pos m l : 0 <= fpart m l.
Proof. apply sm_pos; intros; apply fg_pos. Qed.
Local Lemma fpart_count m l c : 0 <= c ->
 (forall i, (i<m)%nat -> (m<=l+i)%nat -> (l<=m+i)%nat -> 1/x i <= c) ->
 fpart m l <= INR l * c.
Proof.
 intros Hc Hb. unfold fpart.
 eapply Rle_trans with (sm m (fun i => if le_dec (m-l) i then c else 0)).
 - apply sm_le. intros i Hi. unfold fg.
   destruct (le_dec m (l+i)); [destruct (le_dec l (m+i))|];
   destruct (le_dec (m-l) i); first [lia | lra | apply Hb; lia].
 - rewrite fstep by lia. apply Rmult_le_compat_r; [assumption|].
   pose proof (le_INR m (l+(m-l))%nat ltac:(lia)) as H.
   rewrite plus_INR in H. lra.
Qed.
Lemma q0_bound m l : (0<l)%nat -> 0 <= q0 m l <= 4.
Proof.
 intro Hl. destruct l; [lia|]. unfold q0.
 pose proof (lt_0_INR (S l) Hl).
 split.
 - apply fle_div; [lra|]. pose proof (fpart_pos m (S l)); lra.
 - apply fdiv_le; [lra|]. pose proof (fpart_count m (S l) 1 ltac:(lra)
     (fun i _ _ _ => proj2 (finv i))). lra.
Qed.

Local Lemma fsq m :
 0 <= sm m (fun i => 1/(x i)^2) <= 2 - 2 / x m.
Proof.
 split.
 - apply sm_pos; intros i Hi. pose proof (x_ge i). apply fle_div; nra.
 - induction m.
   + unfold x. simpl. lra.
   + change (sm m (fun i=>1/(x i)^2) + 1/(x m)^2 <= 2 - 2 / x (S m)).
     assert (Es : x (S m) = x m + 2) by (unfold x; rewrite S_INR; ring).
     rewrite Es. pose proof (x_ge m).
     assert (Hd : 1 / (x m)^2 <= 2 / x m - 2 / (x m + 2)).
     { replace (2 / x m - 2 / (x m + 2)) with (4 / (x m * (x m+2)))
         by (field; split; lra).
       apply fdiv_le; [nra|].
       replace (4 / (x m * (x m+2)) * (x m)^2) with
         ((4 * x m)/(x m+2)) by (field; split; lra).
       apply fle_div; lra. }
     lra.
Qed.
Lemma q0_zero m : -4 <= q0 m 0 <= 0.
Proof.
 unfold q0. pose proof (fsq m). pose proof (x_ge m).
 assert (0 <= 2/x m) by (apply fle_div; lra). lra.
Qed.

Local Lemma fq_eq m l : (0<l)%nat -> q0 m l = fpart m l / INR l.
Proof. destruct l; [lia|reflexivity]. Qed.

Local Lemma fsmall m l : 0 < INR m -> (0<l)%nat ->
 (forall i, (m<=l+i)%nat -> (l<=m+i)%nat -> INR m <= x i) ->
 q0 m l <= 1/INR m.
Proof.
 intros Hm Hl Hb. rewrite fq_eq by lia. apply fdiv_le; [apply lt_0_INR; lia|].
 rewrite Rmult_comm. apply fpart_count.
 - apply fle_div; lra.
 - intros i _ H1 H2. unfold Rdiv. apply Rmult_le_compat_l; [lra|].
   apply Rinv_le_contravar; [lra|]. apply Hb; assumption.
Qed.
Lemma q0_edge m l : 1000000000000 <= INR m -> (0<l)%nat ->
 (l<=5 \/ 2*m<=l+5)%nat -> q0 m l <= 1/100000000.
Proof.
 intros Hm Hl Hedge. apply Rle_trans with (1 / INR m).
 - apply fsmall; [lra|lia|].
   intros i H1 H2. assert (H : (m <= i+5)%nat) by lia.
   apply le_INR in H. rewrite plus_INR in H. change (INR 5) with (1+1+1+1+1) in H.
   unfold x. lra.
 - apply fdiv_le; lra.
Qed.

(* H_n^2 <= n, since the increment is bounded by
   2n/(2n+1) + 1/(2n+1)^2 <= 1. *)
Local Lemma fharm n : (sm n (fun i=>1/x i))^2 <= INR n.
Proof.
 induction n.
 - simpl. lra.
 - set (H:=sm n (fun i=>1/x i)) in *.
   assert (Hlin : H <= INR n).
   { unfold H. eapply Rle_trans with (sm n (fun _=>1)).
     - apply sm_le. intros i _. apply finv.
     - rewrite sm_const. lra. }
   pose proof (finv n) as [H0 H1].
   assert (E : (2*INR n+1)*(1/x n) = 1).
   { fold (x n). pose proof (x_ge n). field; lra. }
   change ((H + 1/x n)^2 <= INR (S n)).
   rewrite S_INR. nra.
Qed.
Lemma q0_far m l : 1000000000000 <= INR m -> (m<=2*l)%nat ->
 q0 m l <= 1/10000.
Proof.
 intros Hm Hl. apply le_INR in Hl. rewrite mult_INR in Hl.
 change (INR 2) with (1+1) in Hl.
 assert (Hl' : (0<l)%nat) by (apply INR_lt; simpl; lra).
 rewrite fq_eq by lia. apply fdiv_le; [lra|].
 apply Rle_trans with (sm m (fun i=>1/x i)).
 - apply sm_le. intros i Hi. unfold fg. pose proof (finv i).
   destruct (le_dec m (l+i)); [destruct (le_dec l (m+i))|]; lra.
 - pose proof (fharm m) as Hsq. assert (H : sm m (fun i=>1/x i) <= INR m / 100000).
   { nra. }
   lra.
Qed.

(* For a fixed i<m the allowed frequencies are m-i,...,m+i,
   so their 2i+1 reciprocal weights add to exactly one. *)
Local Lemma fpart_total m :
 sm (2*m) (fun k => fpart m (S k)) = INR m.
Proof.
 change (sm (2*m) (fun k => sm m (fun i=>fg m (S k) i)) = INR m). rewrite (sm_swap (2*m) m (fun k i=>fg m (S k) i)).
 transitivity (sm m (fun _=>1)).
 - apply sm_ext. intros i Hi.
   erewrite fband with (a:=(m-S i)%nat) (b:=(m+i)%nat) (c:=1/x i).
   + rewrite plus_INR, minus_INR by lia. rewrite S_INR.
     pose proof (x_ge i). unfold x in *. field; lra.
   + lia.
   + intros k Hk Hki. unfold fg.
     destruct (le_dec m (S k+i)); [destruct (le_dec (S k) (m+i))|];
     first [reflexivity|lia].
   + intros k Hk Hki. unfold fg.
     destruct (le_dec m (S k+i)); [destruct (le_dec (S k) (m+i))|];
     first [reflexivity|lia].
 - rewrite sm_const. ring.
Qed.

Local Lemma fmajor m l : 0 < INR m -> (0<l)%nat ->
 q0 m l <= 1/INR m + (2/INR m) * fpart m l.
Proof.
 intros Hm Hl. pose proof (fpart_pos m l) as Hp.
 destruct (le_dec (2*l) m) as [H|H].
 - apply Rle_trans with (1/INR m).
   + apply fsmall; [lra|lia|]. intros i H1 H2.
     assert (H3 : (m <= 2*i)%nat) by lia. apply le_INR in H3.
     rewrite mult_INR in H3. change (INR 2) with (1+1) in H3.
     unfold x. lra.
   + assert (0 <= 2 / INR m) by (apply fle_div; lra). nra.
 - assert (H2 : (m<=2*l)%nat) by lia. apply le_INR in H2.
   rewrite mult_INR in H2. change (INR 2) with (1+1) in H2.
   rewrite fq_eq by lia. apply Rle_trans with ((2/INR m) * fpart m l).
   + rewrite Rmult_comm. unfold Rdiv at 1. apply Rmult_le_compat_l; [exact Hp|].
     apply fle_div; [lra|]. apply Rmult_le_reg_l with (INR l); [lra|].
     replace (INR l * (/ INR l * INR m)) with (INR m) by (field; lra). lra.
   + assert (0 <= 1 / INR m) by (apply fle_div; lra). lra.
Qed.
Lemma tail_bound m j : 1000000000000 <= INR m -> 0 <= tail m j <= 6.
Proof.
 intro Hm. unfold tail. split.
 - apply sm_pos. intros k Hk. destruct (le_dec j k); [apply q0_bound; lia|lra].
 - apply Rle_trans with
     (sm (2*m) (fun k=>1/INR m + (2/INR m) * fpart m (S k))).
   + apply sm_le. intros k Hk. apply Rle_trans with (q0 m (S k)).
     * destruct (le_dec j k); [lra|apply q0_bound; lia].
     * apply fmajor; [lra|lia].
   + rewrite sm_add, sm_const, sm_mul, fpart_total, mult_INR.
     change (INR 2) with (1+1).
     apply Rle_trans with 4; [apply Req_le; field; lra|lra].
Qed.

(* On the upper half m,...,2m only the i+1 terms m,...,m+i
   remain. Their sum is at least 1/2 for each i. *)
Local Definition fgR m k i :=
  if le_dec m (S k) then fg m (S k) i else 0.
Local Lemma fpart_right m : (0<m)%nat ->
 INR m * (1/2) <= sm (2*m) (fun k => sm m (fgR m k)).
Proof.
 intro Hm. change (INR m*(1/2) <= sm (2*m) (fun k => sm m (fun i=>fgR m k i))).
 rewrite (sm_swap (2*m) m (fun k i=>fgR m k i)).
 rewrite <- sm_const. apply sm_le. intros i Hi.
 erewrite fband with (a:=(m-1)%nat) (b:=(m+i)%nat) (c:=1/x i).
 - rewrite plus_INR, minus_INR by lia. change (INR 1) with 1.
   replace ((INR m + INR i - (INR m - 1)) * (1/x i))
      with ((INR i + 1)/x i) by (unfold Rdiv;ring).
   pose proof (x_ge i). apply fle_div; unfold x in *; lra.
 - lia.
 - intros k Hk Hki. unfold fgR,fg.
   repeat destruct (le_dec _ _); first [reflexivity|lia].
 - intros k Hk Hki. unfold fgR,fg.
   repeat destruct (le_dec _ _); first [reflexivity|lia].
Qed.

Lemma tail_lower m j : 1000000000000 <= INR m -> (j<m)%nat ->
 1/16 <= tail m j.
Proof.
 intros Hm Hj. apply Rle_trans with
   (sm (2*m) (fun k => (1/(2*INR m)) * sm m (fgR m k))).
 - rewrite sm_mul.
   apply Rle_trans with (1/(2*INR m) * (INR m*(1/2))).
   + replace (1/(2*INR m) * (INR m*(1/2))) with (1/4) by (field; lra). lra.
   + apply Rmult_le_compat_l; [apply fle_div;lra|apply fpart_right;lia].
 - unfold tail. apply sm_le. intros k Hk.
   unfold fgR. destruct (le_dec m (S k)) as [H|H].
   + destruct (le_dec j k) as [H'|H']; [|lia].
     change (1/(2*INR m)*fpart m (S k) <= q0 m (S k)).
     rewrite fq_eq by lia. rewrite Rmult_comm.
     unfold Rdiv. rewrite Rmult_1_l.
     apply Rmult_le_compat_l; [apply fpart_pos|].
     apply Rinv_le_contravar; [apply lt_0_INR;lia|].
     assert (Hu : (S k<=2*m)%nat) by lia. apply le_INR in Hu.
     rewrite mult_INR in Hu. change (INR 2) with (1+1) in Hu. lra.
   + rewrite sm_const. destruct (le_dec j k); [|ring_simplify;lra].
     pose proof (q0_bound m (S k) ltac:(lia)). lra.
Qed.
