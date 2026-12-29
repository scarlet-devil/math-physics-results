(* A version of the fixed-point equation using only the two literal index
   loops.  The last index is determined by k+l+r=n-1. *)
Require Export Counterexample Orbit.
From Coq Require Import FunctionalExtensionality.
Open Scope R_scope.

Definition node (m i:nat) : Z := (Z.of_nat i-Z.of_nat m)%Z.
Definition rawCube m a (n:nat) :=
 let v := oddcut m a in
 sm (2*m) (fun i=>sm (2*m) (fun j=>
    v (node m i) * (v (node m j) *
    v (Z.of_nat n-1-node m i-node m j)%Z))).
Definition Dimer m f :=
  nn f /\ (forall i, (m<=i)%nat -> f i=0) /\
  forall n, (n<m)%nat -> self f n = - U^2 * rawCube m (weiss f) n.

Lemma reverse_sm n (g:nat->R) :
 sm n (fun i=>g (n-1-i)%nat) = sm n g.
Proof.
 induction n; [reflexivity|].
 rewrite sm_head. replace (S n-1-0)%nat with n by lia.
 change (g n + sm n (fun i=>g (S n-1-S i)%nat) = sm n g + g n).
 rewrite Rplus_comm. f_equal. rewrite <- IHn. apply sm_ext.
 intros i Hi. f_equal;lia.
Qed.

Lemma ts_raw (g:Z->R) m : ts_window g m -> ts g = sm (2*m) (fun i=>g (node m i)).
Proof.
 intro G. rewrite (ts_eval g m G),sm_add.
 replace (2*m)%nat with (m+m)%nat by lia. rewrite sm_split.
 rewrite (Rplus_comm (sm m (fun i=>g (Z.of_nat i)))).
 f_equal.
 - rewrite <- (reverse_sm m (fun i=>g (node m i))).
   apply sm_ext;intros;unfold node;f_equal;lia.
 - apply sm_ext;intros;unfold node;f_equal;lia.
Qed.

Lemma cv_raw m a v z : cv (oddcut m a) v z =
 sm (2*m) (fun i=>oddcut m a (node m i) * v (z-node m i)%Z).
Proof.
 unfold cv. apply ts_raw. intros k H. rewrite cut_out by (apply idx_outside;exact H). ring.
Qed.

Lemma cube_raw m a n : cube m a n = rawCube m a n.
Proof.
 unfold cube, rawCube. rewrite cv_raw. apply sm_ext. intros.
 rewrite cv_raw,sm_mul. reflexivity.
Qed.
Theorem direct_equiv m f : Dimer m f <-> HardRoot m f.
Proof.
 unfold Dimer,HardRoot. setoid_rewrite cube_raw. reflexivity.
Qed.

(* Direct update in the rescaled variable Y_i = x_i (i Sigma_i) / pi. *)
Definition directUpdate m f i :=
 if lt_dec i m then - (x i/300) * rawCube m (A f) i else 0.
Lemma direct_step m f : directUpdate m f = MapY m f.
Proof.
 apply functional_extensionality. intro i. unfold directUpdate.
 destruct (lt_dec i m);[rewrite update_identity,cube_raw by auto; reflexivity|].
 unfold MapY. destruct lt_dec;[lia|reflexivity].
Qed.

Theorem zero_bath_start m i : (i<m)%nat ->
 start_leading m i = -(x i/300) * rawCube m B i.
Proof.
 intro L. unfold start_leading. destruct lt_dec;[|lia].
 rewrite <-cube_raw. apply zero_bath. exact L.
Qed.

Theorem direct_convergence m p : large m -> Dimer m p ->
 forall f, nn f -> forall k i, Rabs (Nat.iter (S k) (directUpdate m) f i-p i) <= (1/2)^k.
Proof.
 intros L R0 f H k i.
 assert (E0:directUpdate m=MapY m) by (apply functional_extensionality; apply direct_step).
 rewrite E0. apply direct_equiv,hard_equiv in R0. apply orbit_rate;assumption.
Qed.

