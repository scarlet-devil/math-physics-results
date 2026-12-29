(* Main public statements. beta=1, m=N_omega+1. The samples -Delta,-G
   are i times the positive real amplitudes bath,green on positive nodes. *)
Require Export Direct Whole.
Open Scope R_scope.

Definition FullPick (m:nat) (u:nat->R) :=
 forall c : nat -> R, 0 <=
 sm m (fun i=>sm m (fun j=> c i*c j*
  ((1-diskW (u i)*diskW (u j)) /
   (1-diskW (omega i)*diskW (omega j))))).

Theorem pick_exact m u : FullPick m u <-> Pass m u.
Proof.
 unfold Pass. rewrite <-same_PSD. unfold wholePSD,disk_entry,omega.
 assert (D:forall i, PI*(u i/PI)=u i).
 { intro i;field;apply PI_neq0. }
 unfold FullPick. split;intros G c; eapply Rle_trans; [exact (G c) | |exact (G c) |];apply Req_le; apply sm_ext; intros i I; apply sm_ext;intros j J; rewrite !D;reflexivity.
Qed.

(* A single fixed pair of positive parameters, independent of m.
   Existence, strict signs, uniqueness, failure for each of the two
   matrices, and convergence of the normalized iteration are separate
   clauses. The range of uniqueness is precisely Dimer. *)
Theorem dimer_obstruction :
  T = PI * sqrt (1/1000) /\ U = PI^2 / sqrt 300 /\ 0<T /\ 0<U /\
  forall m:nat, 1000000000000<=INR m ->
  exists p:nat->R, Dimer m p /\
    (forall i,(i<m)%nat -> 0<self p i /\ 0<bath p i /\ 0<green p i) /\
    (forall g,Dimer m g -> forall i,p i=g i) /\
    (~FullPick m (bath p)) /\ (~FullPick m (green p)) /\
    (forall f, nn f -> forall k i,
      Rabs (Nat.iter (S k) (directUpdate m) f i-p i) <= (1/2)^k).
Proof.
 split;[reflexivity|]. split;[reflexivity|]. split;[exact T_pos|].
 split;[exact U_pos|]. intros m L.
 destruct (proj2 (proj2 fixed_parameters_all_large) m L)
  as [p [R0 [sign [uniq [D G]]]]].
 pose proof (proj2 (direct_equiv m p) R0) as P.
 exists p. split;[exact P|]. split;[exact sign|].
 split;[intros g H;apply uniq,direct_equiv;exact H|].
 rewrite !pick_exact. split;[exact D|]. split;[exact G|].
 apply direct_convergence;assumption.
Qed.

(* Strong reading of eventual full-matrix positivity, even allowing the
   choice of a new real symmetric admissible root at each cutoff. *)
Definition EventuallyInterpolable :=
  exists N:nat, forall m:nat, (N<=m)%nat ->
    exists p, Dimer m p /\ FullPick m (bath p) /\ FullPick m (green p).
Theorem not_eventually_interpolable : ~ EventuallyInterpolable.
Proof.
 intros [N H]. destruct (archimed 1000000000000) as [K _].
 set (k:=Z.to_nat (up 1000000000000)).
 assert (B0:1000000000000 < INR k).
 { unfold k. rewrite INR_IZR_INZ,Z2Nat.id;[lra|apply le_IZR; simpl; lra]. }
 assert (L:large (N+k)) by (unfold large;rewrite plus_INR;pose proof(pos_INR N);lra).
 destruct (H (N+k)%nat ltac:(lia)) as [p [P [D G]]].
 apply direct_equiv in P. apply pick_exact in D.
 exact (proj1 (both_fail _ _ L P) D).
Qed.

Print Assumptions dimer_obstruction.
Print Assumptions not_eventually_interpolable.
