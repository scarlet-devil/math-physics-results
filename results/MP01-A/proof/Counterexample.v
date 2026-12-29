(* The high-frequency obstruction is uniform in the cutoff.
   All results concern the real particle-hole-symmetric dimer sector. *)
Require Export Bridge Witness Cayley.
Open Scope R_scope.
Definition Pass m (u:nat->R) := DiskPSD m PI (fun i=>u i / PI).
Definition BothPass m f := Pass m (bath f) /\ Pass m (green f).

Lemma pullback X Y Z u v w a :
 0<a -> Witness3.positive3 X Y Z (u*a) (v*a) (w*a) ->
 Witness3.positive3 X Y Z u v w.
Proof.
 intros A P i j k. specialize (P i j k).
 replace (Witness3.pick3 X Y Z (u*a) (v*a) (w*a) i j k) with
  (a*Witness3.pick3 X Y Z u v w i j k) in P
  by (unfold Witness3.pick3,Witness3.entry,Rdiv;ring).
 nra. Qed.

Lemma disk_scaled m (u v:nat->R) a i j k :
  0<a -> (forall n, 0<v n) -> (forall n, u n/PI = v n*a) -> Pass m u ->
  (i<m)%nat -> (j<m)%nat -> (k<m)%nat ->
  Witness3.positive3 (x i) (x j) (x k) (v i) (v j) (v k).
Proof.
 intros A P E H I J K.
 assert (B1: forall n, (n<m)%nat -> 0 < u n/PI).
 { intros;rewrite E;apply Rmult_lt_0_compat;auto. }
 pose proof (disk_triple m PI (fun i=>u i/PI) i j k PI_RGT_0 B1 H I J K) as PA.
 cbn beta in PA. rewrite !E in PA. exact (pullback _ _ _ _ _ _ a A PA). Qed.

Lemma bounds_xyz m : large m ->
  1000000000000<=x (m-2) /\ x (m-1)=x (m-2)+2 /\ x (m-3)=x (m-2)-2.
Proof.
 intro L. pose proof (large_nat m L). unfold large in L. unfold x.
 rewrite !minus_INR by lia. simpl. lra.
Qed.
Lemma dimer_pos f i : nn f ->
  0<Witness3.d mass (x i) (f i) /\ 0<Witness3.g mass (x i) (f i).
Proof.
 intro P. pose proof (xp i).
 assert (Y:0<=Witness3.s (x i) (f i)).
 { unfold Witness3.s,Rdiv. apply Rmult_le_pos; [apply P|apply Rlt_le,Rinv_0_lt_compat; assumption]. }
 assert (D:0<Witness3.d mass (x i) (f i)) by
   (unfold Witness3.d;apply Rdiv_lt_0_compat;unfold mass;lra).
 split;[assumption|]. unfold Witness3.g. apply Rdiv_lt_0_compat;lra.
Qed.
Lemma strict_samples m f : large m -> HardRoot m f -> forall i, (i<m)%nat ->
 0<self f i /\ 0<bath f i /\ 0<green f i.
Proof.
 intros L P i I. pose proof (proj1 P) as N. 
 pose proof (fix_range _ _ L (proj1 (hard_equiv m f) P) i I).
 pose proof (dimer_pos f i N). rewrite bath_scaled,green_scaled by auto.
 pose proof PI_RGT_0;pose proof (xp i). unfold self. 
 split;[apply Rdiv_lt_0_compat;nra|]. split;[nra|apply Rdiv_lt_0_compat;lra].
Qed.

Theorem both_fail m f : large m -> HardRoot m f ->
  (~ Pass m (bath f)) /\ (~ Pass m (green f)).
Proof.
 intros L R0. pose proof (proj1 R0) as N. apply hard_equiv in R0.
 pose proof (large_nat m L) as big.
 destruct (bounds_xyz _ L) as [H [Hx Hy]].
 assert (J:forall i,(i<m)%nat -> 0<=f i<=100)
   by (intros;pose proof (fix_range _ _ L R0 i H0);lra).
 pose proof (Witness3.both_negative (x (m-2)) mass
   (f (m-1)%nat) (f (m-2)%nat) (f (m-3)%nat) H
   ltac:(unfold mass;lra) (J (m-1)%nat ltac:(lia)) (J (m-2)%nat ltac:(lia)) (J (m-3)%nat ltac:(lia))
   (curvature _ _ L R0)) as Bad.
 rewrite <-Hx,<-Hy in Bad. destruct Bad as [D G]. split.
 - intro P. apply D.
   refine (disk_scaled m (bath f) (fun n=>Witness3.d mass (x n) (f n)) 1
       (m-1)%nat (m-2)%nat (m-3)%nat _ _ _ P _ _ _);try lia.
   + lra.
   + intro n. apply dimer_pos;auto.
   + intro n. rewrite bath_scaled by auto;field;apply PI_neq0.
 - intro P. apply G.
   refine (disk_scaled m (green f) (fun n=>Witness3.g mass (x n) (f n)) (/PI^2)
       (m-1)%nat (m-2)%nat (m-3)%nat _ _ _ P _ _ _);try lia.
   + apply Rinv_0_lt_compat. pose proof PI_RGT_0;nra.
   + intro n. apply dimer_pos;auto.
   + intro n. rewrite green_scaled by auto; field;apply PI_neq0.
Qed.

Theorem fixed_parameters_all_large :
  0<T /\ 0<U /\ forall m:nat, 1000000000000<=INR m ->
  exists f:nat->R, HardRoot m f /\
    (forall i,(i<m)%nat -> 0<self f i /\ 0<bath f i /\ 0<green f i) /\
    (forall g, HardRoot m g -> forall i, f i=g i) /\
    (~Pass m (bath f)) /\ (~Pass m (green f)).
Proof.
 split;[apply T_pos|]. split;[apply U_pos|]. intros m L.
 destruct (existence m L) as [f H].
 pose proof (proj2 (hard_equiv m f) H) as J.
 exists f. split;[exact J|]. split;[apply strict_samples; assumption|].
 split;[|apply both_fail; assumption]. intros g G. apply uniqueness with m;try assumption.
 apply hard_equiv; assumption.
Qed.
Definition EventualFullPick :=
 exists N:nat, forall m:nat, (N<=m)%nat -> forall f, HardRoot m f -> BothPass m f.

Theorem refute_eventual_full_Pick : ~ EventualFullPick.
Proof.
 intros [N H]. destruct (archimed 1000000000000) as [K _].
 set (k:=Z.to_nat (up 1000000000000)).
 assert (B0:1000000000000 < INR k).
 { unfold k. rewrite INR_IZR_INZ,Z2Nat.id;[lra|apply le_IZR; simpl; lra]. }
 assert (L:large (N+k)) by (unfold large;rewrite plus_INR;pose proof(pos_INR N);lra).
 destruct (proj2 (proj2 fixed_parameters_all_large) _ L) as [f [P [_ [_ [D G]]]]].
 exact (D (proj1 (H (N+k)%nat ltac:(lia) f P))).
Qed.
Print Assumptions fixed_parameters_all_large.
Print Assumptions refute_eventual_full_Pick.

