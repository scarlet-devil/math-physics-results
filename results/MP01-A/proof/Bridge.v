Require Export Curvature FreeBridge Signed Harmonic Physical.
From Coq Require Import FunctionalExtensionality.
Open Scope R_scope.

(* Literal threefold linear convolution on [-m,m-1] extended by zero. *)
Definition cube m a n :=
 cv (oddcut m a) (cv (oddcut m a) (oddcut m a)) (Z.of_nat n-1)%Z.
Lemma triple m a n :
 x n * cube m a n =
 3 * cv (fun i=>(2*IZR i+1)*oddcut m a i)
   (cv (oddcut m a) (oddcut m a)) (Z.of_nat n-1)%Z.
Proof.
 unfold cube. rewrite <- cube_rule by apply finite_oddcut.
 unfold x. rewrite minus_IZR, INR_IZR_INZ. ring.
Qed.
Lemma leading_cv m n : (n<m)%nat ->
 cv (chi m) (cv (oddcut m B) (oddcut m B)) (Z.of_nat n-1)%Z = - Leading m n.
Proof.
 intro nm. unfold chi. rewrite act_cv by apply odd_cv_sym.
 assert (R:(fun l:nat=>cv (oddcut m B) (oddcut m B) (Z.of_nat l-1)%Z)=q0 m).
 { apply functional_extensionality. apply q0_cv. }
 rewrite R. unfold Leading. rewrite <-free_bridge by auto. ring.
Qed.
Lemma unit_weight m f n : (n<m)%nat ->
 cv (chi m) (cv (oddcut m (A f)) (oddcut m (A f))) (Z.of_nat n-1)%Z
 = - Leading m n - Zed m f n.
Proof.
 intro nm.
 assert (I:cv (oddcut m (A f)) (oddcut m (A f)) =
  (fun z=> cv (oddcut m B) (oddcut m B) z - cv (oddcut m (E f)) (cm m f) z)).
 { apply functional_extensionality. intro z.
   assert (K: forall l:nat, cv (oddcut m (A f)) (oddcut m (A f)) (Z.of_nat l-1)%Z =
      cv (oddcut m B) (oddcut m B) (Z.of_nat l-1)%Z -
       cv (oddcut m (E f)) (cm m f) (Z.of_nat l-1)%Z)
      by (intro; rewrite q_decomp,shift_corr;reflexivity).
   destruct (Z_le_dec (-1) z).
   - replace z with (Z.of_nat (Z.to_nat (z+1))-1)%Z by lia. apply K.
   - specialize (K (Z.to_nat (-1-z))). 
     replace (Z.of_nat (Z.to_nat (-1-z))-1)%Z with (-2-z)%Z in K by lia.
     unfold cm in *. rewrite !odd_cv_sym in K. exact K. }
 rewrite I,cv_sub_r; try apply finite_chi;try (apply finite_cv;apply finite_oddcut).
 rewrite zed_bridge, leading_cv by auto. reflexivity.
Qed.
Lemma rem_cv m f n :
 cv (cap m (F f)) (cv (oddcut m (A f)) (oddcut m (A f))) (Z.of_nat n-1)%Z = Rem m f n.
Proof.
 rewrite act_cv by apply odd_cv_sym.
 unfold Rem. f_equal. apply functional_extensionality. intro l. 
 rewrite q_decomp,q0_cv. reflexivity.
Qed.
Theorem update_identity m f n : (n<m)%nat -> 
 MapY m f n = - (x n/300)*cube m (A f) n.
Proof.
 intro nm. unfold MapY. destruct lt_dec;[|lia].
 replace (- (x n/300)*cube m (A f) n) with (-(x n*cube m (A f) n)/300) by field.
 rewrite triple.
 assert (I : (fun i=>(2*IZR i+1)*oddcut m (A f) i)=(fun i=>chi m i-cap m (F f) i)).
 { apply functional_extensionality. apply weigh_A. }
 rewrite I,cv_sub_l;try apply finite_chi;try apply finite_cap;try (apply finite_cv;apply finite_oddcut).
 rewrite unit_weight,rem_cv by auto. field.
Qed.

(* Zero bath gives the free Weiss samples B/PI. *)
Lemma zero_bath m n : (n<m)%nat ->
 Leading m n/100 = - (x n/300)*cube m B n.
Proof.
 intro nm.
 replace (- (x n/300)*cube m B n) with (-(x n*cube m B n)/300) by field.
 rewrite triple.
 assert (J : (fun i=>(2*IZR i+1)*oddcut m B i)=chi m).
 { apply functional_extensionality. intro i.
   pose proof (signed_x i). unfold chi, oddcut,cap,B.
   rewrite H. destruct (lt_dec (idx i) m);destruct (Z_lt_dec i 0);pose proof (xp (idx i)); field;lra. }
 rewrite J, leading_cv by auto. field.
Qed.

Definition HardRoot (m:nat) (f:nat->R) :=
 nn f /\ (forall i, (m<=i)%nat -> f i=0) /\
 (forall i, (i<m)%nat -> self f i = - U^2 * cube m (weiss f) i).
Theorem hard_equiv m f : HardRoot m f <-> fixY m f.
Proof.
 split.
 - intros [H [T0 G]]. split;[assumption|intro i].
   destruct (lt_dec i m).
   + rewrite update_identity by auto. apply (physical_iff m f i H). apply G;auto.
   + rewrite T0 by lia. unfold MapY. destruct lt_dec;[lia|reflexivity].
 - intros [H G]. split;[assumption|split].
   + intros i I. rewrite G. unfold MapY. destruct lt_dec;[lia|reflexivity].
   + intros i I. apply (physical_iff m f i H). exact (eq_trans (G i) (update_identity m f i I)).
Qed.

