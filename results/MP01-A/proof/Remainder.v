Require Export Updates.
Open Scope R_scope.
Lemma xfar m i : large m -> (m<=4*i)%nat -> W i <= 4 / (INR m)^2.
Proof.
  intros H K. apply le_INR in K. rewrite mult_INR in K.
  replace (INR 4) with 4 in K by (simpl;lra).
  assert (hm: 0<INR m) by (unfold large in *;lra).
  assert (I: INR m <= 2*x i) by (unfold x; lra).
  unfold W. pose proof (xp i).
  apply Rmult_le_reg_r with (x i^2*(INR m)^2).
  { apply Rmult_lt_0_compat; nra. }
  field_simplify;nra. Qed.
Lemma qfar m f l : large m -> nn f -> (m<=2*l)%nat -> Rabs(Q m f l)<=9/1000.
Proof. intros L H Z.
  assert (0<l)%nat by (pose proof (large_nat _ L);lia).
  pose proof (q0_bound m l H0). pose proof (q0_far m l L Z).
  pose proof (abr _ _ (cbd m f l H)).
  unfold Q. apply abb;unfold mass in *;lra. Qed.
Lemma rem_edge m f n : large m -> nn f -> (m<=n+3)%nat ->
  Rabs(Rem m f n) <= 37/1000000.
Proof.
  intros L H K. pose proof (large_nat _ L) as LL.
  unfold Rem,act. eapply Rle_trans;[apply sm_abs|].
  eapply Rle_trans with (r2:=sm m (fun i=> (18/1000*mass)*W i + (40*mass/(INR m)^2))).
  { apply sm_le. intros i Hi. pose proof (wp i).
    assert (pm:0<INR m) by (unfold large in *;lra).
    destruct (le_dec m (4*i)).
    - pose proof (fb f i H). pose proof (xfar _ _ L l).
      eapply Rle_trans; [eapply absmul; [apply nonabs; exact H1|apply absadd;apply qbd; exact H]|].
      replace (40*mass/INR m^2) with (10*mass*(4/INR m^2)) by (unfold Rdiv;ring).
      unfold mass; lra.
    - eapply Rle_trans; [eapply absmul; [apply nonabs;apply fb;exact H|apply absadd;apply qfar;try exact L;try exact H;unfold ndist;lia]|].
      assert(0<40*mass/INR m^2) by (apply Rdiv_lt_0_compat;unfold mass;nra). lra. }
  rewrite sm_add,sm_mul,sm_const.
  pose proof (sumW m). unfold large in L.
  replace (INR m*(40*mass/INR m^2)) with (40*mass/INR m) by (field;lra).
  assert (40*mass/INR m<=1/1000000).
  { apply Rmult_le_reg_r with (INR m); [lra|]. 
    replace (40*mass/INR m*INR m) with (40*mass) by (field;lra).
    unfold mass;lra. }
  unfold mass in *;lra.
Qed.
Lemma lead_edge m : large m ->
  Leading m (m-1)%nat -2*Leading m (m-2)%nat + Leading m (m-3)%nat <= 2/100000000.
Proof.
  intro L. pose proof (large_nat _ L). unfold Leading.
  replace (m-1-(m-1))%nat with 0%nat by lia.
  replace (m-1-(m-2))%nat with 1%nat by lia.
  replace (m-1-(m-3))%nat with 2%nat by lia.
  assert (T:forall j, (j<2*m)%nat -> (j<=4 \/ 2*m<=j+6)%nat ->
     0<=tail m j-tail m (S j)<=1/100000000).
  { intros. rewrite tail_step by lia. split;[apply q0_bound; lia|apply q0_edge;auto;lia]. }
  pose proof (T 0%nat ltac:(lia) ltac:(lia)).
  pose proof (T 1%nat ltac:(lia) ltac:(lia)).
  pose proof (T (m+(m-3))%nat ltac:(lia) ltac:(lia)) as I.
  pose proof (T (m+(m-2))%nat ltac:(lia) ltac:(lia)) as J.
  replace (S (m+(m-3))) with (m+(m-2))%nat in I by lia.
  replace (S (m+(m-2))) with (m+(m-1))%nat in J by lia.
  lra.
Qed.

